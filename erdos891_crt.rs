// Multi-threaded, L1/L2 cache-resident, zero-dependency Rust engine for
// exact Zsigmondy + CRT density bounds on Erdős Problem #891.
//
// Compile: rustc -O -C target-cpu=native erdos891_crt.rs -o erdos891_crt
// Run:     ./erdos891_crt verify     (matches Python bounds to the exact integer)
//          ./erdos891_crt push       (pushes k=2 to L=151200, k=3 to L=1260, k=4 to L=120)

use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

fn sieve_primes(limit: usize) -> Vec<usize> {
    let mut is_p = vec![true; limit + 1];
    is_p[0] = false;
    if limit >= 1 {
        is_p[1] = false;
    }
    let r = (limit as f64).sqrt() as usize;
    for i in 2..=r {
        if is_p[i] {
            let mut j = i * i;
            while j <= limit {
                is_p[j] = false;
                j += i;
            }
        }
    }
    (2..=limit).filter(|&i| is_p[i]).collect()
}

fn mod_pow(mut base: u128, mut exp: u128, m: u128) -> u128 {
    let mut res = 1u128;
    base %= m;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    res
}

fn mod_inv(a: u128, m: u128) -> u128 {
    mod_pow(a, m - 2, m) // m is prime
}

fn mult_order(base: usize, q: usize) -> usize {
    let bm = (base % q) as u128;
    let qm = q as u128;
    let mut x = bm;
    let mut ord = 1usize;
    while x != 1 {
        x = (x * bm) % qm;
        ord += 1;
    }
    ord
}

#[allow(non_snake_case)]
fn odd_divisors_of_L(L: usize, primes: &[usize]) -> Vec<usize> {
    primes
        .iter()
        .copied()
        .take_while(|&r| r <= L)
        .filter(|&r| r >= 3 && L % r == 0)
        .collect()
}

// ---------- k = 2 (P_2 = 6, 2D row-resident) ----------

struct K2PrimeTable {
    ord2: usize,
    ord3: usize,
    // For each t_idx in 0..10 and each r2 in 0..ord2, first_b[t_idx * ord2 + r2]
    // is the unique b in 0..ord3 such that 2^r2 * 3^b == -t (mod q), or usize::MAX if none.
    first_b: Vec<usize>,
}

#[allow(non_snake_case)]
fn build_k2_tables(L: usize, q_bound: usize) -> (Vec<usize>, Vec<K2PrimeTable>) {
    let primes = sieve_primes(q_bound);
    let offsets: [i64; 10] = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5];
    let mut qs = Vec::new();
    let mut tables = Vec::new();

    for &q in &primes {
        if q < 5 {
            continue;
        }
        let qm = q as u128;
        if mod_pow(2, L as u128, qm) != 1 || mod_pow(3, L as u128, qm) != 1 {
            continue;
        }
        let ord2 = mult_order(2, q);
        let ord3 = mult_order(3, q);
        // map 3^b -> b for b in 0..ord3
        let mut map3 = vec![usize::MAX; q];
        let mut cur = 1u128;
        for b in 0..ord3 {
            map3[cur as usize] = b;
            cur = (cur * 3) % qm;
        }
        let mut first_b = vec![usize::MAX; 10 * ord2];
        let mut cur2 = 1u128;
        for r2 in 0..ord2 {
            let inv2 = mod_inv(cur2, qm);
            for (ti, &t) in offsets.iter().enumerate() {
                let target = (((-t).rem_euclid(q as i64)) as u128) % qm;
                let want = (target * inv2) % qm;
                first_b[ti * ord2 + r2] = map3[want as usize];
            }
            cur2 = (cur2 * 2) % qm;
        }
        qs.push(q);
        tables.push(K2PrimeTable {
            ord2,
            ord3,
            first_b,
        });
    }
    (qs, tables)
}

#[allow(non_snake_case)]
fn run_k2(L: usize, q_bound: usize, r_max: usize, threads: usize) -> (u128, u128, f64) {
    let t0 = Instant::now();
    let all_primes = sieve_primes(r_max);
    let odd_r = odd_divisors_of_L(L, &all_primes);
    let (qs, tables) = build_k2_tables(L, q_bound);
    let req: [u8; 10] = [3, 2, 2, 2, 3, 3, 2, 2, 2, 3];
    let win_masks: [u16; 6] = [
        0b0000011111,
        0b0000111110,
        0b0001111100,
        0b0011111000,
        0b0111110000,
        0b1111100000,
    ];

    const BIT_M4: u16 = 1 << 1;
    const BIT_M3: u16 = 1 << 2;
    const BIT_M2: u16 = 1 << 3;
    const BIT_M1: u16 = 1 << 4;
    const BIT_P1: u16 = 1 << 5;
    const BIT_P2: u16 = 1 << 6;
    const BIT_P3: u16 = 1 << 7;
    const BIT_P4: u16 = 1 << 8;

    // Precompute odd_r pairs whose product divides L
    let mut odd_pairs = Vec::new();
    for i in 0..odd_r.len() {
        for j in (i + 1)..odd_r.len() {
            let m = odd_r[i] * odd_r[j];
            if L % m == 0 {
                odd_pairs.push(m);
            }
        }
    }

    let next_row = AtomicUsize::new(0);
    let total_surv: u128 = thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let next_row = &next_row;
            let tables = &tables;
            let odd_r = &odd_r;
            let odd_pairs = &odd_pairs;
            handles.push(s.spawn(move || {
                let mut killed = vec![0u16; L];
                let mut hits = vec![0u8; L];
                let mut local_surv = 0u128;

                loop {
                    let a_start = next_row.fetch_add(16, Ordering::Relaxed);
                    if a_start >= L {
                        break;
                    }
                    let a_end = (a_start + 16).min(L);
                    for a in a_start..a_end {
                        killed.fill(0);

                        // Zsigmondy kills on row a
                        if L % 2 == 0 {
                            if a % 2 == 1 {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M2;
                                    b += 2;
                                }
                            } else {
                                let mut b = 1;
                                while b < L {
                                    killed[b] |= BIT_M3;
                                    b += 2;
                                }
                                let mut b2 = 0;
                                while b2 < L {
                                    killed[b2] |= BIT_M4;
                                    b2 += 2;
                                }
                            }
                        }
                        if L % 4 == 0 && a % 4 == 0 {
                            let mut b = 0;
                            while b < L {
                                killed[b] |= BIT_M1;
                                b += 4;
                            }
                        }
                        for &r in odd_r {
                            let am = a % r;
                            if am == 1 {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M2 | BIT_P2;
                                    b += r;
                                }
                            }
                            if am == 0 {
                                let mut b = 1;
                                while b < L {
                                    killed[b] |= BIT_M3 | BIT_P3;
                                    b += r;
                                }
                            }
                            if am == 2 % r {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M4 | BIT_P4;
                                    b += r;
                                }
                            }
                            let rr = r * r;
                            if L % rr == 0 && a % rr == 0 {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M1 | BIT_P1;
                                    b += rr;
                                }
                            }
                            let r2 = 2 * r;
                            if L % r2 == 0 && a % r2 == 0 {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M1;
                                    b += r2;
                                }
                            }
                        }
                        for &m in odd_pairs {
                            if a % m == 0 {
                                let mut b = 0;
                                while b < L {
                                    killed[b] |= BIT_M1 | BIT_P1;
                                    b += m;
                                }
                            }
                        }

                        // CRT kills on row a (completely L1/L2 cache-resident!)
                        for ti in 0..10 {
                            let need = req[ti];
                            let bit = 1u16 << ti;
                            hits.fill(0);
                            for tab in tables {
                                let r2 = a % tab.ord2;
                                let b0 = tab.first_b[ti * tab.ord2 + r2];
                                if b0 != usize::MAX {
                                    let step = tab.ord3;
                                    let mut b = b0;
                                    while b < L {
                                        hits[b] += 1;
                                        b += step;
                                    }
                                }
                            }
                            for b in 0..L {
                                if hits[b] >= need {
                                    killed[b] |= bit;
                                }
                            }
                        }

                        // Count surviving b in row a
                        for &km in &killed {
                            if (km & win_masks[0]) == 0
                                || (km & win_masks[1]) == 0
                                || (km & win_masks[2]) == 0
                                || (km & win_masks[3]) == 0
                                || (km & win_masks[4]) == 0
                                || (km & win_masks[5]) == 0
                            {
                                local_surv += 1;
                            }
                        }
                    }
                }
                local_surv
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });

    let total_cells = (L as u128) * (L as u128);
    let frac = (total_surv as f64) / (total_cells as f64);
    let mut tail = 1.0f64;
    for &r in &all_primes {
        if r >= 3 && L % r != 0 {
            let rf = r as f64;
            tail *= 1.0 - 2.0 / (rf * rf);
        }
    }
    let total_frac = frac * tail;
    let naive = 3.0 / (2.0f64.ln() * 3.0f64.ln());
    let coeff = naive * total_frac;
    let dt = t0.elapsed().as_secs_f64();
    println!(
        "k=2 L={:>6} | qs={:>2} | odd_r={:?} | surv={}/{} = {:.8} | tail={:.8} | TOTAL<={:.8} (elim={:.2}%) | B_2<={:.6}*(ln X)^2 [{:.2}s]",
        L, qs.len(), odd_r, total_surv, total_cells, frac, tail, total_frac,
        (1.0 - total_frac) * 100.0, coeff, dt
    );
    (total_surv, total_cells, coeff)
}

// ---------- k = 3 (P_3 = 30, 3D slice-resident per a) ----------

struct K3PrimeTable {
    ord2: usize,
    ord3: usize,
    ord5: usize,
    // For each (t_idx, r2, r3) -> first c in 0..ord5, or usize::MAX
    first_c: Vec<usize>,
}

#[allow(non_snake_case)]
fn build_k3_tables(L: usize, q_bound: usize, offsets: &[i64]) -> (Vec<usize>, Vec<K3PrimeTable>) {
    let primes = sieve_primes(q_bound);
    let nt = offsets.len();
    let mut qs = Vec::new();
    let mut tables = Vec::new();

    for &q in &primes {
        if q < 7 {
            continue;
        }
        let qm = q as u128;
        if mod_pow(2, L as u128, qm) != 1
            || mod_pow(3, L as u128, qm) != 1
            || mod_pow(5, L as u128, qm) != 1
        {
            continue;
        }
        let ord2 = mult_order(2, q);
        let ord3 = mult_order(3, q);
        let ord5 = mult_order(5, q);
        let mut map5 = vec![usize::MAX; q];
        let mut cur5 = 1u128;
        for c in 0..ord5 {
            map5[cur5 as usize] = c;
            cur5 = (cur5 * 5) % qm;
        }
        let mut first_c = vec![usize::MAX; nt * ord2 * ord3];
        let mut cur2 = 1u128;
        for r2 in 0..ord2 {
            let mut cur3 = 1u128;
            for r3 in 0..ord3 {
                let inv23 = mod_inv((cur2 * cur3) % qm, qm);
                for (ti, &t) in offsets.iter().enumerate() {
                    let target = (((-t).rem_euclid(q as i64)) as u128) % qm;
                    let want = (target * inv23) % qm;
                    first_c[(ti * ord2 + r2) * ord3 + r3] = map5[want as usize];
                }
                cur3 = (cur3 * 3) % qm;
            }
            cur2 = (cur2 * 2) % qm;
        }
        qs.push(q);
        tables.push(K3PrimeTable {
            ord2,
            ord3,
            ord5,
            first_c,
        });
    }
    (qs, tables)
}

#[allow(non_snake_case)]
fn minimal_windows(P: i64, offsets: &[i64]) -> Vec<u32> {
    let mut wms = Vec::new();
    for n in -(P - 1)..=0 {
        let hi = n + P - 1;
        let mut wm = 0u32;
        for (ti, &t) in offsets.iter().enumerate() {
            if n <= t && t <= hi {
                wm |= 1u32 << ti;
            }
        }
        wms.push(wm);
    }
    wms.sort_unstable();
    wms.dedup();
    wms.iter()
        .copied()
        .filter(|&m| !wms.iter().any(|&o| o != m && (m & o) == o))
        .collect()
}

#[allow(non_snake_case)]
fn run_k3(L: usize, q_bound: usize, r_max: usize, threads: usize) -> (u128, u128, f64) {
    let t0 = Instant::now();
    let all_primes = sieve_primes(r_max);
    let odd_r = odd_divisors_of_L(L, &all_primes);
    // All 14 offsets sharing 2 primes with 30
    let offsets: [i64; 14] = [-24, -20, -18, -15, -12, -10, -6, 6, 10, 12, 15, 18, 20, 24];
    let (qs, tables) = build_k3_tables(L, q_bound, &offsets);
    let win_masks = minimal_windows(30, &offsets);
    let nt = offsets.len();

    let next_a = AtomicUsize::new(0);
    let total_surv: u128 = thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let next_a = &next_a;
            let tables = &tables;
            let odd_r = &odd_r;
            let win_masks = &win_masks;
            handles.push(s.spawn(move || {
                let mut killed = vec![0u16; L];
                let mut hits = vec![0u8; L];
                let mut local_surv = 0u128;

                loop {
                    let a = next_a.fetch_add(1, Ordering::Relaxed);
                    if a >= L {
                        break;
                    }
                    for b in 0..L {
                        killed.fill(0);
                        // Zsigmondy on s_1=15 (-15:3, +15:10), s_2=10 (-10:5, +10:8), s_3=6 (-6:6, +6:7)
                        if L % 2 == 0 {
                            if a % 2 == 0 && b % 2 == 1 {
                                let mut c = 1;
                                while c < L { killed[c] |= 1 << 3; c += 2; }
                            }
                            if a % 2 == 1 && b % 2 == 0 {
                                let mut c = 1;
                                while c < L { killed[c] |= 1 << 5; c += 2; }
                            }
                            if a % 2 == 1 && b % 2 == 1 {
                                let mut c = 0;
                                while c < L { killed[c] |= 1 << 6; c += 2; }
                            }
                        }
                        for &r in odd_r {
                            let am = a % r;
                            let bm = b % r;
                            if am == 0 && bm == 1 {
                                let mut c = 1;
                                while c < L { killed[c] |= (1 << 3) | (1 << 10); c += r; }
                            }
                            if am == 1 && bm == 0 {
                                let mut c = 1;
                                while c < L { killed[c] |= (1 << 5) | (1 << 8); c += r; }
                            }
                            if am == 1 && bm == 1 {
                                let mut c = 0;
                                while c < L { killed[c] |= (1 << 6) | (1 << 7); c += r; }
                            }
                        }
                        for ti in 0..nt {
                            let bit = 1u16 << ti;
                            hits.fill(0);
                            for tab in tables {
                                let r2 = a % tab.ord2;
                                let r3 = b % tab.ord3;
                                let c0 = tab.first_c[(ti * tab.ord2 + r2) * tab.ord3 + r3];
                                if c0 != usize::MAX {
                                    let step = tab.ord5;
                                    let mut c = c0;
                                    while c < L {
                                        hits[c] += 1;
                                        c += step;
                                    }
                                }
                            }
                            for c in 0..L {
                                if hits[c] >= 2 {
                                    killed[c] |= bit;
                                }
                            }
                        }
                        for &km in &killed {
                            let km32 = km as u32;
                            if win_masks.iter().any(|&wm| (km32 & wm) == 0) {
                                local_surv += 1;
                            }
                        }
                    }
                }
                local_surv
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });

    let total_cells = (L as u128).pow(3);
    let frac = (total_surv as f64) / (total_cells as f64);
    let mut tail = 1.0f64;
    for &r in &all_primes {
        if r >= 3 && L % r != 0 {
            let rf = r as f64;
            tail *= 1.0 - 3.0 / (rf * rf * rf);
        }
    }
    let total_frac = frac * tail;
    let naive = 30.0 / (6.0 * 2.0f64.ln() * 3.0f64.ln() * 5.0f64.ln());
    let coeff = naive * total_frac;
    let dt = t0.elapsed().as_secs_f64();
    println!(
        "k=3 L={:>4} | qs={:>2} | odd_r={:?} | surv={}/{} = {:.8} | tail={:.8} | TOTAL<={:.8} (elim={:.2}%) | B_3<={:.6}*(ln X)^3 [{:.2}s]",
        L, qs.len(), odd_r, total_surv, total_cells, frac, tail, total_frac,
        (1.0 - total_frac) * 100.0, coeff, dt
    );
    (total_surv, total_cells, coeff)
}

// ---------- k = 4 (P_4 = 210, 4D line-resident per (a,b,c)) ----------

struct K4PrimeTable {
    ord2: usize,
    ord3: usize,
    ord5: usize,
    ord7: usize,
    first_d: Vec<usize>,
}

#[allow(non_snake_case)]
fn build_k4_tables(L: usize, q_bound: usize, offsets: &[i64]) -> (Vec<usize>, Vec<K4PrimeTable>) {
    let primes = sieve_primes(q_bound);
    let nt = offsets.len();
    let mut qs = Vec::new();
    let mut tables = Vec::new();
    for &q in &primes {
        if q < 11 {
            continue;
        }
        let qm = q as u128;
        if mod_pow(2, L as u128, qm) != 1
            || mod_pow(3, L as u128, qm) != 1
            || mod_pow(5, L as u128, qm) != 1
            || mod_pow(7, L as u128, qm) != 1
        {
            continue;
        }
        let ord2 = mult_order(2, q);
        let ord3 = mult_order(3, q);
        let ord5 = mult_order(5, q);
        let ord7 = mult_order(7, q);
        let mut map7 = vec![usize::MAX; q];
        let mut cur7 = 1u128;
        for d in 0..ord7 {
            map7[cur7 as usize] = d;
            cur7 = (cur7 * 7) % qm;
        }
        let mut first_d = vec![usize::MAX; nt * ord2 * ord3 * ord5];
        let mut cur2 = 1u128;
        for r2 in 0..ord2 {
            let mut cur3 = 1u128;
            for r3 in 0..ord3 {
                let mut cur5 = 1u128;
                for r5 in 0..ord5 {
                    let inv = mod_inv((cur2 * cur3 % qm) * cur5 % qm, qm);
                    let base_idx = ((r2 * ord3 + r3) * ord5 + r5) * nt;
                    for (ti, &t) in offsets.iter().enumerate() {
                        let target = (((-t).rem_euclid(q as i64)) as u128) % qm;
                        first_d[base_idx + ti] = map7[((target * inv) % qm) as usize];
                    }
                    cur5 = (cur5 * 5) % qm;
                }
                cur3 = (cur3 * 3) % qm;
            }
            cur2 = (cur2 * 2) % qm;
        }
        qs.push(q);
        tables.push(K4PrimeTable {
            ord2,
            ord3,
            ord5,
            ord7,
            first_d,
        });
    }
    (qs, tables)
}

#[allow(non_snake_case)]
fn run_k4(L: usize, q_bound: usize, r_max: usize, threads: usize) -> (u128, u128, f64) {
    let t0 = Instant::now();
    let all_primes = sieve_primes(r_max);
    let odd_r = odd_divisors_of_L(L, &all_primes);
    let mut offsets: Vec<i64> = Vec::new();
    for &s in &[30i64, 42, 70, 105] {
        let mut m = 1i64;
        while s * m < 210 {
            offsets.push(s * m);
            offsets.push(-s * m);
            m += 1;
        }
    }
    offsets.sort_unstable();
    offsets.dedup();
    let idx_of = |val: i64| offsets.iter().position(|&x| x == val).unwrap();
    let bm = [idx_of(-105), idx_of(-70), idx_of(-42), idx_of(-30)];
    let bp = [idx_of(105), idx_of(70), idx_of(42), idx_of(30)];
    let (qs, tables) = build_k4_tables(L, q_bound, &offsets);
    let win_masks = minimal_windows(210, &offsets);
    let nt = offsets.len();

    let next_a = AtomicUsize::new(0);
    let total_surv: u128 = thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let next_a = &next_a;
            let tables = &tables;
            let odd_r = &odd_r;
            let win_masks = &win_masks;
            handles.push(s.spawn(move || {
                let mut killed = vec![0u32; L];
                let mut hits = vec![0u8; L];
                let mut local_surv = 0u128;
                loop {
                    let a = next_a.fetch_add(1, Ordering::Relaxed);
                    if a >= L {
                        break;
                    }
                    for b in 0..L {
                        for c in 0..L {
                            killed.fill(0);
                            // Zsigmondy r=2 and odd r | L
                            for j in 0..4 {
                                let tgt = [
                                    if j == 0 { 0 } else { 1 },
                                    if j == 1 { 0 } else { 1 },
                                    if j == 2 { 0 } else { 1 },
                                    if j == 3 { 0 } else { 1 },
                                ];
                                if L % 2 == 0 && a % 2 == tgt[0] && b % 2 == tgt[1] && c % 2 == tgt[2] {
                                    let bit = 1u32 << bm[j];
                                    let mut d = tgt[3];
                                    while d < L { killed[d] |= bit; d += 2; }
                                }
                                for &r in odd_r {
                                    if a % r == tgt[0] && b % r == tgt[1] && c % r == tgt[2] {
                                        let bit = (1u32 << bm[j]) | (1u32 << bp[j]);
                                        let mut d = tgt[3];
                                        while d < L { killed[d] |= bit; d += r; }
                                    }
                                }
                            }
                            for ti in 0..nt {
                                let bit = 1u32 << ti;
                                hits.fill(0);
                                for tab in tables {
                                    let r2 = a % tab.ord2;
                                    let r3 = b % tab.ord3;
                                    let r5 = c % tab.ord5;
                                    let d0 = tab.first_d[((r2 * tab.ord3 + r3) * tab.ord5 + r5) * nt + ti];
                                    if d0 != usize::MAX {
                                        let step = tab.ord7;
                                        let mut d = d0;
                                        while d < L {
                                            hits[d] += 1;
                                            d += step;
                                        }
                                    }
                                }
                                for d in 0..L {
                                    if hits[d] >= 2 {
                                        killed[d] |= bit;
                                    }
                                }
                            }
                            for &km in &killed {
                                if win_masks.iter().any(|&wm| (km & wm) == 0) {
                                    local_surv += 1;
                                }
                            }
                        }
                    }
                }
                local_surv
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });

    let total_cells = (L as u128).pow(4);
    let frac = (total_surv as f64) / (total_cells as f64);
    let mut tail = 1.0f64;
    for &r in &all_primes {
        if r >= 3 && L % r != 0 {
            let rf = r as f64;
            tail *= 1.0 - 4.0 / (rf * rf * rf * rf);
        }
    }
    let total_frac = frac * tail;
    let naive = 210.0 / (24.0 * 2.0f64.ln() * 3.0f64.ln() * 5.0f64.ln() * 7.0f64.ln());
    let coeff = naive * total_frac;
    let dt = t0.elapsed().as_secs_f64();
    println!(
        "k=4 L={:>3} | qs={:>2} | odd_r={:?} | surv={}/{} = {:.8} | tail={:.8} | TOTAL<={:.8} (elim={:.2}%) | B_4<={:.6}*(ln X)^4 [{:.2}s]",
        L, qs.len(), odd_r, total_surv, total_cells, frac, tail, total_frac,
        (1.0 - total_frac) * 100.0, coeff, dt
    );
    (total_surv, total_cells, coeff)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("verify");
    let threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    println!("Erdős #891 Rust CRT+Zsigmondy engine | threads={}", threads);

    match mode {
        "verify" => {
            let (s2, t2, _) = run_k2(15_120, 200_000, 100_000, threads);
            assert_eq!(s2, 85_823_472);
            assert_eq!(t2, 228_614_400);
            let (s3, t3, _) = run_k3(240, 200_000, 100_000, threads);
            assert_eq!(s3, 9_746_488);
            assert_eq!(t3, 13_824_000);
            let (s4, t4, _) = run_k4(60, 200_000, 100_000, threads);
            assert_eq!(s4, 11_623_180);
            assert_eq!(t4, 12_960_000);
            println!("*** EXACT MATCH WITH PYTHON ON ALL 3 THEOREMS ***");
        }
        "push" => {
            // k = 2: 22.86B cells, 68 primes!
            let (s2, t2, _) = run_k2(151_200, 500_000, 100_000, threads);
            assert_eq!(t2, 22_861_440_000);
            let _ = s2;
            // k = 3: 1.26B, 2.00B, and 16.00B cells (up to 21 primes!)
            run_k3(1_080, 500_000, 100_000, threads);
            run_k3(1_260, 500_000, 100_000, threads);
            run_k3(2_520, 500_000, 100_000, threads);
            // k = 4: 1.05B cells (7 primes) and 3.32B cells (7 primes)!
            run_k4(180, 500_000, 100_000, threads);
            run_k4(240, 500_000, 100_000, threads);
        }
        _ => eprintln!("Usage: erdos891_crt [verify|push]"),
    }
}
