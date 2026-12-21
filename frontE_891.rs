// Front E — 2-generator second moment: exact discrete-log ratios lambda(q,p)
// for primes q = 3 (mod 4) with (q-1)/2 free of odd prime factors <= D.
//
// Zero dependencies. Build:
//   rustc -O -C target-cpu=native frontE_891.rs -o frontE_891
// Usage:
//   frontE_891 <Q> <D> <A> [out.json]
// Defaults: Q = 1000000, D = 23, A = 2.
//
// For every q in S = {q prime > 3 : q = 3 mod 4, (q-1)/2 has no odd prime
// factor <= D} and every prime p | m_q = (q-1)/2 with image order exponent
// emax >= 1, the p-Sylow projection of <4,9> mod q is cyclic of order
// p^{emax}.  Writing it additively (generator g) gives reduced logs u,v in
// Z/p^{emax}, at least one a unit; lambda(q,p) = [u:v] in P^1(F_p).
//
// A pair (q1,q2) colliding at p (lambda(q1,p) = lambda(q2,p)) has a local
// gluing factor G_p = p^k > 1 (joint image index in the product of the two
// p-Sylow images); otherwise G_p = 1.  Global G_exact = prod_p G_p.
// The correlation ratios are
//
//   R = [ sum_{q1<q2} (G(q1,q2)-1)/(M1 M2) ] / [ sum_{q1<q2} 1/(M1 M2) ],
//
// with G = G_exact (exact 2-generator) or G = gcd(M1,M2) (crude), where
// M_q = |<4,9> mod q|.  This reproduces the old Q=10^5,D=23 headline
// (0.014456... exact; ~0.485 crude, quoted 0.4848/0.01445).

use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

fn sieve_bool(n: usize) -> Vec<bool> {
    let mut is_p = vec![true; n + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut i = 2usize;
    while i * i <= n {
        if is_p[i] {
            let mut j = i * i;
            while j <= n {
                is_p[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    is_p
}

fn spf_sieve(n: usize) -> Vec<u32> {
    let mut spf = vec![0u32; n + 1];
    for i in 2..=n {
        if spf[i] == 0 {
            spf[i] = i as u32;
            if (i as u64) * (i as u64) <= n as u64 {
                let mut j = i * i;
                while j <= n {
                    if spf[j] == 0 {
                        spf[j] = i as u32;
                    }
                    j += i;
                }
            }
        }
    }
    spf
}

fn mul_mod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64 % m;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = mul_mod(r, a, m);
        }
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    r
}

fn bsgs(g: u64, h: u64, order: u64, q: u64) -> Option<u64> {
    if h == 1 {
        return Some(0);
    }
    let m = (order as f64).sqrt().ceil() as u64;
    let mut table: HashMap<u64, u64> = HashMap::with_capacity((m as usize) * 2 + 1);
    let mut cur = 1u64;
    for j in 0..m {
        table.entry(cur).or_insert(j);
        cur = mul_mod(cur, g, q);
    }
    let gm = pow_mod(g, m, q);
    let inv_gm = pow_mod(gm, q - 2, q);
    let mut gamma = h % q;
    for i in 0..=m {
        if let Some(&j) = table.get(&gamma) {
            let x = i * m + j;
            if x < order {
                return Some(x);
            }
        }
        gamma = mul_mod(gamma, inv_gm, q);
    }
    None
}

fn vp_u64(mut x: u64, p: u64) -> u32 {
    if x == 0 {
        return 1_000_000;
    }
    let mut c = 0u32;
    while x % p == 0 {
        x /= p;
        c += 1;
    }
    c
}

fn vp_i128(mut x: i128, p: u64) -> u32 {
    if x == 0 {
        return 1_000_000;
    }
    if x < 0 { x = -x; }
    let pp = p as i128;
    let mut c = 0u32;
    while x % pp == 0 {
        x /= pp;
        c += 1;
    }
    c
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Clone, Copy)]
struct Occ {
    idx: u32,
    emax: u32,
    u: u64,
    v: u64,
}

struct RangeStats {
    name: &'static str,
    n_primes: u64,
    incidences: u64,
    pair_tiles: u64,
    collisions: u64,
    expected: f64,
    variance: f64,
    local_exact_weight: f64,
    local_crude_weight: f64,
    pair_excess_sum: f64,
    max_excess_p: u64,
    max_excess: f64,
}

impl RangeStats {
    fn new(name: &'static str) -> Self {
        RangeStats {
            name,
            n_primes: 0,
            incidences: 0,
            pair_tiles: 0,
            collisions: 0,
            expected: 0.0,
            variance: 0.0,
            local_exact_weight: 0.0,
            local_crude_weight: 0.0,
            pair_excess_sum: 0.0,
            max_excess_p: 0,
            max_excess: f64::NEG_INFINITY,
        }
    }
    fn z(&self) -> f64 {
        if self.variance > 0.0 {
            (self.collisions as f64 - self.expected) / self.variance.sqrt()
        } else {
            0.0
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let qmax: u64 = args.get(1).map(|s| s.parse().expect("Q")).unwrap_or(1_000_000);
    let dmax: u64 = args.get(2).map(|s| s.parse().expect("D")).unwrap_or(23);
    let aexp: f64 = args.get(3).map(|s| s.parse().expect("A")).unwrap_or(2.0);
    let out_path = args.get(4).cloned();
    let t0 = Instant::now();

    assert!(qmax >= 1000, "Q too small");
    let qbits = qmax as usize;
    let is_p = sieve_bool(qbits);
    let primes: Vec<u64> = (2..=qmax).filter(|&i| is_p[i as usize]).collect();
    let small_odd: Vec<u64> = primes.iter().cloned().filter(|&p| p >= 3 && p <= dmax).collect();
    let spf = spf_sieve((qmax / 2 + 2) as usize);

    let mut qs: Vec<u64> = Vec::new();
    for &q in &primes {
        if q <= 3 || q % 4 != 3 { continue; }
        let m = (q - 1) / 2;
        if small_odd.iter().all(|&p| m % p != 0) {
            qs.push(q);
        }
    }
    let nq = qs.len();
    let mut ms: Vec<u64> = Vec::with_capacity(nq);
    let mut m_orders: Vec<u64> = Vec::with_capacity(nq);
    let mut occ_by_p: HashMap<u64, Vec<Occ>> = HashMap::new();
    let mut inactive_total: u64 = 0;
    let mut n_m_lt_m: u64 = 0;
    // factorization of each M_q (for divisor-sum crude identity) stored as Vec<(p,e)>
    let mut m_order_fac: Vec<Vec<(u64, u32)>> = Vec::with_capacity(nq);

    for (idx, &q) in qs.iter().enumerate() {
        let m = (q - 1) / 2;
        ms.push(m);
        let mut n = m;
        let mut fac: Vec<(u64, u32)> = Vec::new();
        while n > 1 {
            let p = spf[n as usize] as u64;
            let mut e = 0u32;
            while n % p == 0 {
                n /= p;
                e += 1;
            }
            fac.push((p, e));
        }
        let mut mq = 1u64;
        let mut mq_fac: Vec<(u64, u32)> = Vec::new();
        for &(p, e) in &fac {
            let pe = p.pow(e);
            let g;
            let mut a = 2u64;
            loop {
                let h = pow_mod(a, (q - 1) / pe, q);
                if pow_mod(h, pe / p, q) != 1 {
                    g = h;
                    break;
                }
                a += 1;
                assert!(a < 10_000, "failed generator q={} p={}", q, p);
            }
            let a4 = pow_mod(4, m / pe, q);
            let a9 = pow_mod(9, m / pe, q);
            let u_full = bsgs(g, a4, pe, q).expect("dlog 4");
            let v_full = bsgs(g, a9, pe, q).expect("dlog 9");
            assert_eq!(pow_mod(g, u_full, q), a4, "log4 check q={} p={}", q, p);
            assert_eq!(pow_mod(g, v_full, q), a9, "log9 check q={} p={}", q, p);
            let vpu = vp_u64(u_full, p).min(e);
            let vpv = vp_u64(v_full, p).min(e);
            let emax = e - vpu.min(vpv);
            if emax == 0 {
                inactive_total += 1;
                continue;
            }
            mq *= p.pow(emax);
            mq_fac.push((p, emax));
            let scale = p.pow(e - emax);
            let u_red = (u_full / scale) % p.pow(emax);
            let v_red = (v_full / scale) % p.pow(emax);
            assert!(u_red % p != 0 || v_red % p != 0);
            let g_scaled = pow_mod(g, scale, q);
            assert_eq!(pow_mod(g_scaled, u_red, q), a4);
            assert_eq!(pow_mod(g_scaled, v_red, q), a9);
            occ_by_p.entry(p).or_default().push(Occ {
                idx: idx as u32,
                emax,
                u: u_red,
                v: v_red,
            });
            let _ = g; // g itself only used to build the scaled generator above
        }
        if mq != m { n_m_lt_m += 1; }
        m_orders.push(mq);
        m_order_fac.push(mq_fac);
    }

    let lnq = (qmax as f64).ln();
    let small_thr = lnq.powf(aexp) as u64;
    let sqrtq = (qmax as f64).sqrt().floor() as u64;

    let mut rs = [
        RangeStats::new("small"),
        RangeStats::new("medium"),
        RangeStats::new("large"),
    ];

    // Denominator sum_{q1<q2} 1/(M1 M2)
    let mut s1 = 0.0f64;
    let mut s2 = 0.0f64;
    let mut s1_m = 0.0f64;
    let mut s2_m = 0.0f64;
    for i in 0..nq {
        let w = 1.0 / m_orders[i] as f64;
        s1 += w;
        s2 += w * w;
        let wm = 1.0 / ms[i] as f64;
        s1_m += wm;
        s2_m += wm * wm;
    }
    let denom = (s1 * s1 - s2) / 2.0;
    let denom_m = (s1_m * s1_m - s2_m) / 2.0;

    // Global crude numerator via gcd = sum_{d|a,d|b} phi(d):
    // map d -> (sum 1/M_i over d|M_i, sum 1/M_i^2, phi(d)).
    let mut div_stats: HashMap<u64, (f64, f64, u64)> = HashMap::new();
    for i in 0..nq {
        let w = 1.0 / m_orders[i] as f64;
        let w2 = w * w;
        let fac = &m_order_fac[i];
        let mut divs: Vec<(u64, u64)> = vec![(1u64, 1u64)];
        for &(p, e) in fac {
            let mut new_divs = Vec::with_capacity(divs.len() * (e as usize + 1));
            for &(d, phi_d) in &divs {
                new_divs.push((d, phi_d));
                let mut pe = 1u64;
                let mut phipe = 1u64;
                for a in 1..=e {
                    pe *= p;
                    if a == 1 { phipe = p - 1; } else { phipe *= p; }
                    new_divs.push((d * pe, phi_d * phipe));
                }
            }
            divs = new_divs;
        }
        for (d, phi_d) in divs {
            let ent = div_stats.entry(d).or_insert((0.0, 0.0, phi_d));
            ent.0 += w;
            ent.1 += w2;
        }
    }
    let mut crude_numer = 0.0f64;
    for (&d, &(sd, td, phi_d)) in div_stats.iter() {
        if d >= 2 {
            crude_numer += phi_d as f64 * (sd * sd - td) / 2.0;
        }
    }
    let r_crude = crude_numer / denom;
    // same crude ratio with m weights would need a second map; skip: report M weights
    // (M_q = m_q for all measured Q up to 10^7 except 10 q at 10^7, see JSON note).

    // Weighted crude numerator with m weights (for legacy comparison) computed only
    // from the p-loop local sums plus cross terms; at Q<=10^6 M=m so equal anyway.

    let mut pair_exact: HashMap<u64, u64> = HashMap::new();
    let mut p_list: Vec<u64> = occ_by_p.keys().cloned().collect();
    p_list.sort_unstable();

    struct PDiag { p: u64, range: usize, n: u64, pairs: u64, coll: u64, exp: f64, max_class: u64 }
    let mut diags: Vec<PDiag> = Vec::new();

    for &p in &p_list {
        let occ = &occ_by_p[&p];
        let n = occ.len() as u64;
        if n == 0 { continue; }
        let range = if p <= small_thr { 0 } else if p <= sqrtq { 1 } else { 2 };
        let pairs = n * (n - 1) / 2;

        // lambda values
        let mut lams: Vec<(u64, usize)> = Vec::with_capacity(occ.len());
        let mut w_by_exp: HashMap<u32, (f64, f64)> = HashMap::new();
        for (oi, o) in occ.iter().enumerate() {
            let um = o.u % p;
            let vm = o.v % p;
            let lam = if um != 0 {
                mul_mod(vm, pow_mod(um, p - 2, p), p)
            } else {
                assert!(vm != 0);
                p
            };
            lams.push((lam, oi));
            let w = 1.0 / m_orders[o.idx as usize] as f64;
            let ent = w_by_exp.entry(o.emax).or_insert((0.0, 0.0));
            ent.0 += w;
            ent.1 += w * w;
        }
        lams.sort_unstable_by_key(|x| x.0);

        // collision runs
        let mut coll: u64 = 0;
        let mut max_class: u64 = 1;
        let mut local_exact_add = 0.0f64;
        let mut i = 0usize;
        while i < lams.len() {
            let mut j = i + 1;
            while j < lams.len() && lams[j].0 == lams[i].0 { j += 1; }
            let c = (j - i) as u64;
            if c > max_class { max_class = c; }
            if c >= 2 {
                coll += c * (c - 1) / 2;
                // update exact pair map only for colliding pairs
                for aa in i..j {
                    let o1 = occ[lams[aa].1];
                    for bb in (aa + 1)..j {
                        let o2 = occ[lams[bb].1];
                        let e1 = o1.emax as i64;
                        let e2 = o2.emax as i64;
                        let u1 = o1.u as i128;
                        let v1 = o1.v as i128;
                        let u2 = o2.u as i128;
                        let v2 = o2.v as i128;
                        let delta = u1 * v2 - v1 * u2;
                        let k = (vp_i128(delta, p) as i64)
                            .min(e1 + vp_u64(o2.u, p) as i64)
                            .min(e2 + vp_u64(o1.u, p) as i64)
                            .min(e1 + vp_u64(o2.v, p) as i64)
                            .min(e2 + vp_u64(o1.v, p) as i64)
                            .min(e1 + e2);
                        assert!(k >= 1, "collision must give G_p>1");
                        let g_p = p.pow(k as u32);
                        let (ia, ib) = if o1.idx < o2.idx {
                            (o1.idx, o2.idx)
                        } else {
                            (o2.idx, o1.idx)
                        };
                        let key = ((ia as u64) << 32) | (ib as u64);
                        let ent = pair_exact.entry(key).or_insert(1u64);
                        *ent = ent.saturating_mul(g_p);
                        let w1 = 1.0 / m_orders[o1.idx as usize] as f64;
                        let w2 = 1.0 / m_orders[o2.idx as usize] as f64;
                        local_exact_add += w1 * w2 * (g_p as f64 - 1.0);
                    }
                }
            }
            i = j;
        }

        // local crude pair sum grouped by emax
        let mut exps: Vec<u32> = w_by_exp.keys().cloned().collect();
        exps.sort_unstable();
        let mut local_crude_add = 0.0f64;
        for a in 0..exps.len() {
            let (wa, ta) = w_by_exp[&exps[a]];
            // same-exponent pairs
            let same = (wa * wa - ta) / 2.0;
            local_crude_add += (p.pow(exps[a]) - 1) as f64 * same;
            for b in (a + 1)..exps.len() {
                let (wb, _tb) = w_by_exp[&exps[b]];
                local_crude_add += (p.pow(exps[a]) - 1) as f64 * wa * wb;
            }
        }

        let exp = pairs as f64 / (p as f64 + 1.0);
        let var = pairs as f64 * (p as f64) / ((p as f64 + 1.0) * (p as f64 + 1.0));
        {
            let st = &mut rs[range];
            st.n_primes += 1;
            st.incidences += n;
            st.pair_tiles += pairs;
            st.collisions += coll;
            st.expected += exp;
            st.variance += var;
            st.pair_excess_sum += coll as f64 - exp;
            st.local_exact_weight += local_exact_add;
            st.local_crude_weight += local_crude_add;
            let ex = coll as f64 - exp;
            if ex > st.max_excess {
                st.max_excess = ex;
                st.max_excess_p = p;
            }
        }
        diags.push(PDiag { p, range, n, pairs, coll, exp, max_class });
    }

    // Global exact numerator
    let mut w_exact = 0.0f64;
    let mut w_crude_pairmap = 0.0f64; // only over G>1 pairs for sanity (not full crude)
    let mut pairs_g_exact_gt1: u64 = 0;
    for (key, &gex) in pair_exact.iter() {
        let ia = (*key >> 32) as usize;
        let ib = (*key & 0xffff_ffff) as usize;
        let m1 = m_orders[ia];
        let m2 = m_orders[ib];
        let w = 1.0 / (m1 as f64 * m2 as f64);
        w_exact += w * (gex as f64 - 1.0);
        if gcd_u64(m1, m2) > 1 { w_crude_pairmap += w * (gcd_u64(m1, m2) as f64 - 1.0); }
        pairs_g_exact_gt1 += 1;
    }
    let r_exact = w_exact / denom;
    let _ = w_crude_pairmap;
    let _ = denom_m;
    let _ = s1_m;

    let elapsed = t0.elapsed().as_secs_f64();

    println!("Front E — 2-generator second moment");
    println!("Q={} D={} A={} | |S|={} primes q | M_q<m for {} q | inactive (p|m, p not| M)= {}",
             qmax, dmax, aexp, nq, n_m_lt_m, inactive_total);
    println!("thresholds: small p <= {} = (ln Q)^A ; medium {} < p <= {} = Q^1/2 ; large p > {}",
             small_thr, small_thr, sqrtq, sqrtq);
    println!("correlation ratio (weights 1/(M1 M2)): exact = {:.9}, crude = {:.9}", r_exact, r_crude);
    println!("pairs with G_exact>1: {} (stored in pair map)", pairs_g_exact_gt1);
    for st in &rs {
        if st.incidences == 0 { continue; }
        println!("range {:<6}: p-count={} incidences={} pair-tiles={} collisions={} expected={:.3} z={:.2} ratio={:.4} excess={:+.1} localR_exact={:.6} localR_crude={:.6}",
                 st.name, st.n_primes, st.incidences, st.pair_tiles, st.collisions,
                 st.expected, st.z(),
                 if st.expected > 0.0 { st.collisions as f64 / st.expected } else { 0.0 },
                 st.pair_excess_sum,
                 st.local_exact_weight / denom, st.local_crude_weight / denom);
    }
    println!("elapsed {:.2}s", elapsed);

    if let Some(path) = out_path {
        let f = File::create(&path).expect("create json");
        let mut w = BufWriter::new(f);
        writeln!(w, "{{").unwrap();
        writeln!(w, "  \"source\": \"frontE_891.rs\",").unwrap();
        writeln!(w, "  \"Q\": {}, \"D\": {}, \"A\": {},", qmax, dmax, aexp).unwrap();
        writeln!(w, "  \"num_q_in_S\": {}, \"num_q_M_lt_m\": {}, \"inactive_p_incidences\": {},", nq, n_m_lt_m, inactive_total).unwrap();
        writeln!(w, "  \"small_threshold\": {}, \"sqrt_Q\": {},", small_thr, sqrtq).unwrap();
        writeln!(w, "  \"correlation_ratio_exact\": {:.12},", r_exact).unwrap();
        writeln!(w, "  \"correlation_ratio_crude\": {:.12},", r_crude).unwrap();
        writeln!(w, "  \"denominator_Mweights\": {:.12},", denom).unwrap();
        writeln!(w, "  \"pairs_G_exact_gt1\": {},", pairs_g_exact_gt1).unwrap();
        writeln!(w, "  \"ranges\": [").unwrap();
        for (i, st) in rs.iter().enumerate() {
            let comma = if i + 1 < rs.len() { "," } else { "" };
            writeln!(w, "    {{\"name\": \"{}\", \"p_count\": {}, \"incidences\": {}, \"pair_tiles\": {}, \"collisions\": {}, \"expected\": {:.9}, \"variance\": {:.9}, \"z\": {:.9}, \"ratio_actual_expected\": {:.9}, \"excess_sum\": {:.9}, \"local_R_exact\": {:.12}, \"local_R_crude\": {:.12}, \"max_excess_p\": {}, \"max_excess\": {:.6}}}{}",
                     st.name, st.n_primes, st.incidences, st.pair_tiles, st.collisions,
                     st.expected, st.variance, st.z(),
                     if st.expected > 0.0 { st.collisions as f64 / st.expected } else { 0.0 },
                     st.pair_excess_sum,
                     st.local_exact_weight / denom, st.local_crude_weight / denom,
                     st.max_excess_p, if st.max_excess.is_finite() { st.max_excess } else { 0.0 }, comma).unwrap();
        }
        writeln!(w, "  ],").unwrap();
        diags.sort_by(|a, b| b.pairs.cmp(&a.pairs).then(a.p.cmp(&b.p)));
        writeln!(w, "  \"top_primes_by_pair_tiles\": [").unwrap();
        let take = diags.len().min(20);
        for (i, d) in diags.iter().take(take).enumerate() {
            let comma = if i + 1 < take { "," } else { "" };
            writeln!(w, "    {{\"p\": {}, \"range\": \"{}\", \"n_p\": {}, \"pair_tiles\": {}, \"collisions\": {}, \"expected\": {:.6}, \"max_class\": {}}}{}",
                     d.p, rs[d.range].name, d.n, d.pairs, d.coll, d.exp, d.max_class, comma).unwrap();
        }
        writeln!(w, "  ]").unwrap();
        writeln!(w, "}}").unwrap();
        println!("wrote {}", path);
    }
}
