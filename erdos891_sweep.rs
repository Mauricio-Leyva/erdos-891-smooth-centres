// erdos891_sweep.rs — independent zero-dependency Rust sweep engine for
// Erdős Problem #891 (smooth-centre reduction + direct omega(x) testing).
//
// Build:
//   rustc -O -C target-cpu=native erdos891_sweep.rs -o erdos891_sweep
// Usage:
//   erdos891_sweep run <k> <exp10> <out.json> [threads]
//   erdos891_sweep selftest
//
// Design notes:
// * Independent of verify_sweep_891.py / sweep_push_891.py (no code shared).
// * Dynamic work stealing: every worker grabs the next centre with an atomic
//   fetch_add(1); this interleaves the expensive small centres across ALL
//   threads (fixes the F12 chunk-serialisation defect).  A monitor thread
//   prints real progress every 2 seconds from an atomic completed counter.
// * For x <= SIEVE_MAX = 12,000,000 the decision omega(x) > k uses a direct
//   omega sieve table; for larger x it strips the k base primes, trial-divides
//   by primes <= 5000, then uses deterministic Miller-Rabin (first 13 prime
//   bases <= 41; deterministic below psi_13), exact prime-power tests and
//   Pollard-Brent.
// * 128-bit safety: all arithmetic is u128, with Montgomery multiplication
//   (2 x 64-bit limbs, R = 2^128) for moduli >= 2^64.  The program refuses to
//   run if limit + P - 1 >= psi_13 = 3,317,044,064,679,887,385,961,981, so
//   every reported primality decision is 100% deterministic (Sorenson &
//   Webster 2017, Theorem 1.1).

use std::cmp::Ordering;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering as AOrd};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

const PSI13: u128 = 3_317_044_064_679_887_385_961_981;
const SIEVE_MAX: usize = 12_000_000;
const PROGRESS_SECS: u64 = 2;

fn bases_for_k(k: u32) -> &'static [u64] {
    match k {
        2 => &[2, 3],
        3 => &[2, 3, 5],
        4 => &[2, 3, 5, 7],
        5 => &[2, 3, 5, 7, 11],
        6 => &[2, 3, 5, 7, 11, 13],
        7 => &[2, 3, 5, 7, 11, 13, 17],
        _ => panic!("unsupported k {}", k),
    }
}

fn primorial(k: u32) -> u64 {
    let primes: [u64; 8] = [2, 3, 5, 7, 11, 13, 17, 19];
    let mut p = 1u64;
    for i in 0..(k as usize) {
        p *= primes[i];
    }
    p
}

fn next_primorial(k: u32) -> u128 {
    let primes: [u64; 8] = [2, 3, 5, 7, 11, 13, 17, 19];
    let mut p = 1u128;
    for i in 0..=k as usize {
        p *= primes[i] as u128;
    }
    p
}

fn trial_primes(limit: u64) -> Vec<u64> {
    let n = limit as usize;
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
    (2..=n).filter(|&i| is_p[i]).map(|i| i as u64).collect()
}

fn build_omega_sieve(n: usize) -> Vec<u8> {
    let mut om = vec![0u8; n + 1];
    for i in 2..=n {
        if om[i] == 0 {
            let mut j = i;
            while j <= n {
                om[j] += 1;
                j += i;
            }
        }
    }
    om
}

// ------------------------- arithmetic mod u128 -------------------------

fn add_mod(a: u128, b: u128, m: u128) -> u128 {
    debug_assert!(a < m && b < m);
    if a >= m - b { a - (m - b) } else { a + b }
}

fn mul_mod_slow(mut a: u128, mut b: u128, m: u128) -> u128 {
    // reference O(log b) double-and-add (for selftest only)
    a %= m;
    b %= m;
    let mut r = 0u128;
    while b > 0 {
        if b & 1 == 1 {
            r = add_mod(r, a, m);
        }
        a = add_mod(a, a, m);
        b >>= 1;
    }
    r
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn inv64_odd(a: u64) -> u64 {
    // Newton iteration mod 2^64; a must be odd
    let mut x = 1u64;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    x
}

#[derive(Clone, Copy)]
struct Mont {
    m: u128,
    n0: u64,
    r: u128,  // R mod m, R = 2^128
    r2: u128, // R^2 mod m
}

impl Mont {
    fn new(m: u128) -> Self {
        assert!(m > 1 && (m & 1) == 1, "Montgomery modulus must be odd >1");
        assert!(m < (1u128 << 126), "modulus too large for 2-limb Montgomery");
        let m0 = m as u64;
        let inv = inv64_odd(m0);
        let n0 = inv.wrapping_neg();
        let mut r = 1u128 % m;
        for _ in 0..128 {
            r = add_mod(r, r, m);
        }
        let mut r2 = r;
        for _ in 0..128 {
            r2 = add_mod(r2, r2, m);
        }
        Mont { m, n0, r, r2 }
    }

    #[inline]
    fn mul(&self, a: u128, b: u128) -> u128 {
        debug_assert!(a < self.m && b < self.m);
        let a0 = a as u64;
        let a1 = (a >> 64) as u64;
        let b0 = b as u64;
        let b1 = (b >> 64) as u64;
        let m0 = self.m as u64;
        let m1 = (self.m >> 64) as u64;
        let mut t = [0u64; 5];
        // schoolbook a*b (2x2 limbs)
        let prod = a0 as u128 * b0 as u128;
        t[0] = prod as u64;
        let mut carry = prod >> 64;
        let prod = a0 as u128 * b1 as u128 + carry;
        t[1] = prod as u64;
        carry = prod >> 64;
        t[2] = carry as u64;
        let prod = a1 as u128 * b0 as u128 + t[1] as u128;
        t[1] = prod as u64;
        carry = prod >> 64;
        let prod = a1 as u128 * b1 as u128 + t[2] as u128 + carry;
        t[2] = prod as u64;
        carry = prod >> 64;
        t[3] = carry as u64;
        // Montgomery reduction (2 limbs)
        for i in 0..2 {
            let u = t[i].wrapping_mul(self.n0);
            let cur = t[i] as u128 + u as u128 * m0 as u128;
            t[i] = cur as u64;
            let mut c = cur >> 64;
            let cur = t[i + 1] as u128 + u as u128 * m1 as u128 + c;
            t[i + 1] = cur as u64;
            c = cur >> 64;
            let mut idx = i + 2;
            while c > 0 && idx < 5 {
                let cur2 = t[idx] as u128 + c;
                t[idx] = cur2 as u64;
                c = cur2 >> 64;
                idx += 1;
            }
        }
        debug_assert_eq!(t[0], 0);
        debug_assert_eq!(t[1], 0);
        debug_assert_eq!(t[4], 0);
        let mut res = (t[2] as u128) | ((t[3] as u128) << 64);
        if res >= self.m {
            res -= self.m;
        }
        res
    }

    #[inline]
    fn to_mont(&self, x: u128) -> u128 {
        self.mul(x % self.m, self.r2)
    }
    #[inline]
    fn from_mont(&self, x: u128) -> u128 {
        self.mul(x, 1)
    }
    fn pow(&self, base: u128, exp: u128) -> u128 {
        let mut a = self.to_mont(base % self.m);
        let mut res = self.r;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                res = self.mul(res, a);
            }
            a = self.mul(a, a);
            e >>= 1;
        }
        self.from_mont(res)
    }
    /// exponentiation returning the result in Montgomery representation
    fn pow_mont(&self, base: u128, exp: u128) -> u128 {
        let mut a = self.to_mont(base % self.m);
        let mut res = self.r;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                res = self.mul(res, a);
            }
            a = self.mul(a, a);
            e >>= 1;
        }
        res
    }
}

fn pow_mod_u128(base: u128, exp: u128, m: u128) -> u128 {
    if m <= u64::MAX as u128 {
        let mut a = base % m;
        let mut r = 1u128;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                r = (r * a) % m;
            }
            a = (a * a) % m;
            e >>= 1;
        }
        r
    } else {
        Mont::new(m).pow(base, exp)
    }
}

const MR_BASES: [u128; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];

/// Deterministic Miller-Rabin for n < psi_13 (bases 2..41).
fn is_prime(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u128; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &SMALL {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    if n < 41 * 41 {
        return true;
    }
    let d0 = n - 1;
    let s = d0.trailing_zeros();
    let d = d0 >> s;
    if n <= u64::MAX as u128 {
        for &a in &MR_BASES {
            let a = a % n;
            let mut x = pow_mod_u128(a, d, n);
            if x == 1 || x == n - 1 {
                continue;
            }
            let mut composite = true;
            for _ in 1..s {
                x = (x * x) % n;
                if x == n - 1 {
                    composite = false;
                    break;
                }
            }
            if composite {
                return false;
            }
        }
        true
    } else {
        let ctx = Mont::new(n);
        let neg_one_m = n - ctx.r; // Montgomery representation of -1
        for &a in &MR_BASES {
            let mut x = ctx.pow_mont(a, d);
            if x == ctx.r || x == neg_one_m {
                continue;
            }
            let mut composite = true;
            for _ in 1..s {
                x = ctx.mul(x, x);
                if x == neg_one_m {
                    composite = false;
                    break;
                }
            }
            if composite {
                return false;
            }
        }
        true
    }
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let bits = 128 - n.leading_zeros();
    let mut lo = 0u128;
    let mut hi = 1u128 << ((bits + 1) / 2);
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if mid <= n / mid {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

fn pow_cmp(base: u128, e: u32, n: u128) -> Ordering {
    let mut r = 1u128;
    for _ in 0..e {
        if r > n / base {
            return Ordering::Greater;
        }
        r *= base;
    }
    r.cmp(&n)
}

fn iroot_exact(n: u128, e: u32) -> Option<u128> {
    if e == 2 {
        let r = isqrt_u128(n);
        return if r * r == n { Some(r) } else { None };
    }
    if n < 2 {
        return None;
    }
    let bits = 128 - n.leading_zeros();
    let mut hi = 1u128 << ((bits + e - 1) / e);
    while pow_cmp(hi, e, n) == Ordering::Less {
        hi <<= 1;
    }
    let mut lo = 2u128;
    while lo <= hi {
        let mid = (lo + hi) / 2;
        match pow_cmp(mid, e, n) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => {
                if mid == 0 {
                    break;
                }
                hi = mid - 1;
            }
        }
    }
    None
}

const EXP_PRIMES: [u32; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

/// If n = p^a (p prime, a>=1) return Some(p); else None.
/// Precondition: n has no prime factor <= 5000 (only affects loop bound,
/// still correct for any n).
fn base_if_prime_power(mut n: u128) -> Option<u128> {
    if n < 2 {
        return None;
    }
    let mut guard = 0;
    loop {
        guard += 1;
        assert!(guard < 100);
        if is_prime(n) {
            return Some(n);
        }
        let bits = 128 - n.leading_zeros();
        let max_exp = bits / 12 + 1; // log2(5003) > 12
        let mut reduced = false;
        for &e in &EXP_PRIMES {
            if e > max_exp {
                break;
            }
            if let Some(r) = iroot_exact(n, e) {
                n = r;
                reduced = true;
                break;
            }
        }
        if !reduced {
            return None;
        }
    }
}

#[derive(Clone, Copy)]
enum ModRep {
    Fast(u128),
    Mont(Mont),
}

impl ModRep {
    fn new(n: u128) -> Self {
        if n <= u64::MAX as u128 {
            ModRep::Fast(n)
        } else {
            ModRep::Mont(Mont::new(n))
        }
    }
    #[inline]
    fn n(&self) -> u128 {
        match self {
            ModRep::Fast(n) => *n,
            ModRep::Mont(m) => m.m,
        }
    }
    #[inline]
    fn from_int(&self, x: u128) -> u128 {
        match self {
            ModRep::Fast(n) => x % n,
            ModRep::Mont(m) => m.to_mont(x % m.m),
        }
    }
    #[inline]
    fn mul(&self, a: u128, b: u128) -> u128 {
        match self {
            ModRep::Fast(n) => (a * b) % n,
            ModRep::Mont(m) => m.mul(a, b),
        }
    }
    #[inline]
    fn add(&self, a: u128, b: u128) -> u128 {
        add_mod(a, b, self.n())
    }
    #[inline]
    fn diff_mod(&self, a: u128, b: u128) -> u128 {
        let n = self.n();
        if a >= b { a - b } else { a + n - b }
    }
}

fn pollard_brent(n: u128, max_iters: u64) -> Option<u128> {
    if n % 2 == 0 {
        return Some(2);
    }
    let rep = ModRep::new(n);
    let one = rep.from_int(1);
    let y0 = rep.from_int(2);
    for &c0 in &[1u64, 3, 5, 7, 11, 13, 17, 19, 23, 29] {
        let c = rep.from_int(c0 as u128);
        let mut y = y0;
        let mut r = 1u64;
        let mut q = one;
        let mut g = 1u128;
        let mut x = y;
        let mut ys = y;
        let mut iters = 0u64;
        while g == 1 && iters < max_iters {
            x = y;
            for _ in 0..r {
                y = rep.add(rep.mul(y, y), c);
            }
            let mut k = 0u64;
            while k < r && g == 1 && iters < max_iters {
                ys = y;
                let lim = std::cmp::min(128, r - k);
                for _ in 0..lim {
                    y = rep.add(rep.mul(y, y), c);
                    let d = rep.diff_mod(x, y);
                    q = rep.mul(q, d);
                    iters += 1;
                }
                g = gcd_u128(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if g == n {
            g = 1;
            while g == 1 && iters < max_iters + 100_000 {
                ys = rep.add(rep.mul(ys, ys), c);
                let d = rep.diff_mod(x, ys);
                g = gcd_u128(d, n);
                iters += 1;
            }
        }
        if g > 1 && g < n {
            return Some(g);
        }
    }
    None
}

struct EngineCfg {
    k: u32,
    bases: &'static [u64],
    trial_tail: Vec<u64>,
    killer: u128,
}

/// Direct test omega(x) > k.  If omega_sieve is non-empty and x is in range,
/// uses the precomputed direct omega table (mathematically exact).
fn omega_gt_k(x: u128, cfg: &EngineCfg, omega_sieve: &[u8]) -> bool {
    if x <= 1 {
        return false;
    }
    if x < cfg.killer {
        return false; // least integer with k+1 distinct primes
    }
    if !omega_sieve.is_empty() && x < omega_sieve.len() as u128 {
        return omega_sieve[x as usize] > cfg.k as u8;
    }
    let k = cfg.k;
    let mut n = x;
    let mut count = 0u32;
    for &p in cfg.bases {
        let pp = p as u128;
        if n % pp == 0 {
            count += 1;
            while n % pp == 0 {
                n /= pp;
            }
        }
    }
    if n == 1 {
        return false;
    }
    if count >= k {
        return true;
    }
    for &p in &cfg.trial_tail {
        let pp = p as u128;
        if pp * pp > n {
            // n > 1 is prime
            return count + 1 > k;
        }
        if n % pp == 0 {
            count += 1;
            if count > k {
                return true;
            }
            while n % pp == 0 {
                n /= pp;
            }
            if n == 1 {
                return false;
            }
            if count >= k {
                return true; // remaining n > 1 contributes a new prime
            }
        }
    }
    if n == 1 {
        return false;
    }
    // All prime factors of n exceed 5000.
    if count >= k {
        return true;
    }
    if base_if_prime_power(n).is_some() {
        return count + 1 > k;
    }
    // n has at least 2 distinct prime factors
    if count + 2 > k {
        return true;
    }
    let need = (k + 1 - count) as usize; // >= 3
    let mut found: Vec<u128> = Vec::new();
    let mut stack: Vec<u128> = vec![n];
    while let Some(m) = stack.pop() {
        if m == 1 {
            continue;
        }
        if let Some(b) = base_if_prime_power(m) {
            if !found.contains(&b) {
                found.push(b);
                if found.len() >= need {
                    return true;
                }
            }
        } else {
            let d = pollard_brent(m, 400_000).expect("Pollard-Brent failed");
            stack.push(d);
            stack.push(m / d);
        }
    }
    found.len() >= need
}

// ------------------------- offsets & centre checks -------------------------

fn build_offset_order(P: u64, bases: &[u64]) -> Vec<i32> {
    let span = (P - 1) as i32;
    let mut items: Vec<(i32, i32, i32)> = Vec::with_capacity(2 * (P as usize - 1));
    for t in 1..P {
        let mut sh = 0i32;
        for &p in bases {
            if t % p == 0 {
                sh += 1;
            }
        }
        let ti = t as i32;
        items.push((-sh, ti, ti));
        items.push((-sh, ti, -ti));
    }
    items.sort_unstable();
    debug_assert_eq!(items.len(), 2 * (P as usize - 1));
    debug_assert_eq!(span, (P - 1) as i32);
    items.into_iter().map(|x| x.2).collect()
}

#[inline]
fn check_centre(
    c: u128,
    cfg: &EngineCfg,
    order: &[i32],
    omega_sieve: &[u8],
) -> Option<(u128, u128)> {
    let P = primorial(cfg.k) as u128;
    let mut lo = c + 1 - P; // c >= P so >= 1
    let mut hi = c + P - 1;
    if hi - lo + 1 < P {
        return None;
    }
    for &t in order {
        let x = if t >= 0 {
            c + t as u128
        } else {
            c - (-t) as u128
        };
        if x < lo || x > hi {
            continue;
        }
        if omega_gt_k(x, cfg, omega_sieve) {
            if t > 0 {
                hi = x - 1;
            } else {
                lo = x + 1;
            }
            if hi < lo || hi - lo + 1 < P {
                return None;
            }
        }
    }
    let cand_hi = hi + 1 - P;
    let n_hi = if cand_hi < c { cand_hi } else { c };
    if lo <= n_hi {
        Some((lo, n_hi))
    } else {
        None
    }
}

fn gen_smooth_multiples(bases: &[u64], limit: u128) -> Vec<u128> {
    let P = primorial(bases.len() as u32) as u128;
    if P > limit {
        return Vec::new();
    }
    let mut out: Vec<u128> = vec![P];
    for &p in bases {
        let pp = p as u128;
        let old_len = out.len();
        let mut new_items: Vec<u128> = Vec::new();
        for i in 0..old_len {
            let x = out[i];
            if x <= limit / pp {
                let mut v = x * pp;
                while v <= limit {
                    new_items.push(v);
                    if v > limit / pp {
                        break;
                    }
                    v *= pp;
                }
            }
        }
        out.extend(new_items);
    }
    out.sort_unstable();
    out
}

#[derive(Clone, Debug)]
struct BadRange {
    c: u128,
    n_lo: u128,
    n_hi: u128,
}

struct RunResult {
    k: u32,
    P: u64,
    exp10: u32,
    limit: u128,
    centres: u128,
    bad_count: u128,
    distinct_bad_centres: u128,
    last_n: Option<u128>,
    last_c: Option<u128>,
    ranges: Vec<BadRange>,
    elapsed_secs: f64,
    threads: usize,
}

fn format_u128_for_json(x: u128) -> String {
    format!("\"{}\"", x)
}

fn write_result_json(res: &RunResult, path: &str) -> std::io::Result<()> {
    let f = File::create(path)?;
    let mut w = BufWriter::new(f);
    writeln!(w, "{{")?;
    writeln!(w, "  \"source\": \"erdos891_sweep.rs\",")?;
    writeln!(w, "  \"k\": {}, \"P\": {}, \"exp10\": {},", res.k, res.P, res.exp10)?;
    writeln!(w, "  \"limit\": {},", format_u128_for_json(res.limit))?;
    writeln!(w, "  \"centres\": {},", res.centres)?;
    writeln!(w, "  \"bad_count\": {},", res.bad_count)?;
    writeln!(w, "  \"distinct_bad_centres\": {},", res.distinct_bad_centres)?;
    match res.last_n {
        Some(v) => writeln!(w, "  \"last_n\": {},", format_u128_for_json(v))?,
        None => writeln!(w, "  \"last_n\": null,")?,
    }
    match res.last_c {
        Some(v) => writeln!(w, "  \"last_c\": {},", format_u128_for_json(v))?,
        None => writeln!(w, "  \"last_c\": null,")?,
    }
    writeln!(w, "  \"unresolved\": 0,")?;
    writeln!(w, "  \"deterministic\": true,")?;
    writeln!(w, "  \"psi13\": {},", format_u128_for_json(PSI13))?;
    writeln!(w, "  \"max_tested_bound\": {},", format_u128_for_json(res.limit + res.P as u128 - 1))?;
    writeln!(w, "  \"threads\": {}, \"seconds\": {:.3},", res.threads, res.elapsed_secs)?;
    writeln!(w, "  \"ranges\": [")?;
    for (i, r) in res.ranges.iter().enumerate() {
        let comma = if i + 1 < res.ranges.len() { "," } else { "" };
        writeln!(
            w,
            "    {{\"c\": {}, \"n_lo\": {}, \"n_hi\": {}, \"count\": {}}}{}",
            format_u128_for_json(r.c),
            format_u128_for_json(r.n_lo),
            format_u128_for_json(r.n_hi),
            r.n_hi - r.n_lo + 1,
            comma
        )?;
    }
    writeln!(w, "  ]")?;
    writeln!(w, "}}")?;
    Ok(())
}

fn run_sweep(k: u32, exp10: u32, threads: usize, out_path: Option<String>) -> RunResult {
    let t0 = Instant::now();
    let bases = bases_for_k(k);
    let P = primorial(k);
    let limit: u128 = 10u128.pow(exp10);
    assert!(
        limit + (P as u128) - 1 < PSI13,
        "refusing: limit + P - 1 >= psi_13; primality would not be 100% deterministic"
    );
    let mut all_trial = trial_primes(5000);
    let last_base = *bases.last().unwrap();
    all_trial.retain(|&p| p > last_base);
    let cfg = EngineCfg {
        k,
        bases,
        trial_tail: all_trial,
        killer: next_primorial(k),
    };
    println!(
        "=== erdos891_sweep (independent Rust engine) k={} exp10={} | P={} | threads={} ===",
        k, exp10, P, threads
    );
    println!(
        "    deterministic bound: limit + P - 1 < psi_13 = {} (TRUE)",
        PSI13
    );
    let t_pre = Instant::now();
    let order = build_offset_order(P, bases);
    let omega_sieve = build_omega_sieve(SIEVE_MAX);
    let centres = gen_smooth_multiples(bases, limit);
    let ncent = centres.len();
    println!(
        "    setup: {} offsets, omega_sieve<= {}, {} smooth centres ({:.2}s)",
        order.len(),
        SIEVE_MAX,
        ncent,
        t_pre.elapsed().as_secs_f64()
    );

    let next_idx = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let results: Mutex<Vec<Vec<BadRange>>> = Mutex::new(Vec::new());
    let (stop_tx, stop_rx) = std::sync::mpsc::channel::<()>();
    let t_start = Instant::now();

    thread::scope(|scope| {
        // monitor thread: real progress from atomic completed-centre counter
        let done_ref = &done;
        let ncent_copy = ncent;
        let monitor = scope.spawn(move || {
            let tmon = Instant::now();
            loop {
                match stop_rx.recv_timeout(Duration::from_secs(PROGRESS_SECS)) {
                    Ok(_) | Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                }
                let d = done_ref.load(AOrd::Relaxed);
                let el = tmon.elapsed().as_secs_f64();
                let pct = if ncent_copy > 0 {
                    100.0 * d as f64 / ncent_copy as f64
                } else {
                    100.0
                };
                let rate = d as f64 / el.max(1e-9);
                let eta = if rate > 0.0 && d < ncent_copy {
                    (ncent_copy - d) as f64 / rate
                } else {
                    0.0
                };
                println!(
                    "    progress {}/{} ({:.2}%) | {:.0} centres/s | elapsed {:.0}s | eta {:.0}s",
                    d, ncent_copy, pct, rate, el, eta
                );
                if d >= ncent_copy {
                    break;
                }
            }
        });
        // worker threads
        let mut handles = Vec::new();
        for _wid in 0..threads {
            let next_ref = &next_idx;
            let done_ref = &done;
            let results_ref = &results;
            let centres_ref = &centres;
            let order_ref = &order;
            let cfg_ref = &cfg;
            let sieve_ref = &omega_sieve;
            let h = scope.spawn(move || {
                let mut local: Vec<BadRange> = Vec::new();
                loop {
                    let i = next_ref.fetch_add(1, AOrd::Relaxed);
                    if i >= centres_ref.len() {
                        break;
                    }
                    let c = centres_ref[i];
                    if let Some((n_lo, n_hi)) = check_centre(c, cfg_ref, order_ref, sieve_ref) {
                        local.push(BadRange { c, n_lo, n_hi });
                    }
                    done_ref.fetch_add(1, AOrd::Relaxed);
                }
                results_ref.lock().unwrap().push(local);
            });
            handles.push(h);
        }
        for h in handles {
            h.join().unwrap();
        }
        drop(stop_tx);
        monitor.join().unwrap();
    });

    let elapsed = t_start.elapsed().as_secs_f64();
    let mut ranges: Vec<BadRange> = Vec::new();
    for v in results.into_inner().unwrap() {
        ranges.extend(v);
    }
    ranges.sort_by_key(|r| (r.n_lo, r.n_hi, r.c));
    let bad_count: u128 = ranges.iter().map(|r| r.n_hi - r.n_lo + 1).sum();
    let distinct_bad_centres = ranges.len() as u128;
    let mut last_n: Option<u128> = None;
    let mut last_c: Option<u128> = None;
    for r in &ranges {
        if last_n.map_or(true, |x| r.n_hi > x) {
            last_n = Some(r.n_hi);
            last_c = Some(r.c);
        }
    }
    println!(
        "DONE k={} @ 10^{} | centres={} | bad_starts={} | distinct_bad_centres={} | last_n={:?} (c={:?}) | unresolved=0 | {:.1}s",
        k,
        exp10,
        ncent,
        bad_count,
        distinct_bad_centres,
        last_n,
        last_c,
        elapsed
    );
    let res = RunResult {
        k,
        P,
        exp10,
        limit,
        centres: ncent as u128,
        bad_count,
        distinct_bad_centres,
        last_n,
        last_c,
        ranges,
        elapsed_secs: elapsed,
        threads,
    };
    if let Some(path) = out_path {
        write_result_json(&res, &path).expect("write JSON");
        println!("wrote {}", path);
    }
    let _ = t0;
    res
}

// ----------------------------- selftest -----------------------------

fn selftest() {
    println!("erdos891_sweep selftest");
    // 1. Montgomery vs slow mulmod for random 65..86-bit moduli
    let mut state: u128 = 0x1234_5678_9abc_def0_1357_2468_ace0_bdf1u128;
    let mut next = || -> u128 {
        state = state
            .wrapping_mul(6364136223846793005u128)
            .wrapping_add(1442695040888963407u128);
        state
    };
    for _ in 0..200 {
        let m = ((1u128 << 65) | (next() & ((1u128 << 20) - 1)) | 1u128)
            + (next() % (1u128 << 40)) * 2; // stay odd, ~65-81 bits
        let m = if m >= (1u128 << 82) { m % (1u128 << 81) | 1 } else { m };
        let ctx = Mont::new(m);
        for _ in 0..20 {
            let a = next() % m;
            let b = next() % m;
            let want = mul_mod_slow(a, b, m);
            let got = ctx.from_mont(ctx.mul(ctx.to_mont(a), ctx.to_mont(b)));
            assert_eq!(got, want, "Mont mul mismatch m={}", m);
        }
    }
    println!("  PASS: Montgomery mul mod (4000 random products vs double-and-add)");

    // 2. primality known cases and small trial comparison
    for p in [2u128, 3, 5, 97, 65537, 1_000_000_007, (1u128 << 61) - 1] {
        assert!(is_prime(p), "is_prime failed on prime {}", p);
    }
    for c in [0u128, 1, 4, 9, 341550071728321, 1_000_000_007u128 * 1_000_000_009u128] {
        assert!(!is_prime(c), "is_prime failed on composite {}", c);
    }
    for n in 2u128..2000 {
        let mut pr = true;
        let mut d = 2u128;
        while d * d <= n {
            if n % d == 0 {
                pr = false;
                break;
            }
            d += 1;
        }
        assert_eq!(is_prime(n), pr, "is_prime mismatch at {}", n);
    }
    // 80-bit (and >2^64) primality checks in the Montgomery path (all < psi_13 or clearly composite)
    let p22: u128 = 10_000_000_000_000_000_000_009; // prime (MR bases <=41 deterministic < psi_13)
    let p20: u128 = 100_000_000_000_000_000_039; // prime > 2^64
    assert!(p22 > u64::MAX as u128 && p20 > u64::MAX as u128);
    assert!(is_prime(p22), "Mont is_prime failed on 1e22+9");
    assert!(is_prime(p20), "Mont is_prime failed on 1e20+39");
    assert!(!is_prime(p22 * 1_000_003u128), "Mont is_prime failed on composite");
    assert!(!is_prime(p22 * 1_000_000_007u128), "Mont is_prime failed on 1e31 semiprime");
    println!("  PASS: is_prime known/small/80-bit checks (incl. Mont path >2^64)");

    // 3. prime power tests
    assert_eq!(base_if_prime_power(5003u128 * 5003 * 5003), Some(5003));
    assert_eq!(base_if_prime_power(5003u128 * 5009), None);
    assert_eq!(base_if_prime_power(5003u128 * 5003 * 5009 * 5009), None); // (5003*5009)^2, not prime power? actually = (5003*5009)^2, base composite
    println!("  PASS: prime-power tests");

    // 4. direct omega vs sieve table for x <= 20000 all k, plus random large x
    let om = build_omega_sieve(SIEVE_MAX);
    for k in 2u32..=7 {
        let bases = bases_for_k(k);
        let mut trial = trial_primes(5000);
        trial.retain(|&p| p > *bases.last().unwrap());
        let cfg = EngineCfg {
            k,
            bases,
            trial_tail: trial,
            killer: next_primorial(k),
        };
        for x in 1u128..=20000 {
            let want = om[x as usize] > k as u8;
            let got = omega_gt_k(x, &cfg, &[]);
            assert_eq!(got, want, "omega mismatch k={} x={}", k, x);
        }
        // random in (SIEVE_MAX, 3e9): compare with direct sieve? use independent
        // trial factoring for random x <= 3e8 is too slow; test selected large
        // products of distinct >5000 primes and prime powers via Pollard path:
    }
    println!("  PASS: omega_gt_k direct == sieve for x<=20000, k=2..7");

    // 5. Pollard path tests (numbers > SIEVE_MAX, all factors > 5000)
    let cfg2 = {
        let bases = bases_for_k(2);
        let mut trial = trial_primes(5000);
        trial.retain(|&p| p > *bases.last().unwrap());
        EngineCfg { k: 2, bases, trial_tail: trial, killer: next_primorial(2) }
    };
    let n3 = 5003u128 * 5009 * 5011;
    assert!(n3 > SIEVE_MAX as u128);
    assert!(omega_gt_k(n3, &cfg2, &[]));
    let n2 = 5003u128 * 5009;
    assert!(!omega_gt_k(n2, &cfg2, &[]));
    let n2pp = 5003u128 * 5003 * 5009;
    assert!(!omega_gt_k(n2pp, &cfg2, &[])); // 2 distinct primes -> omega=2 not >2
    // a 3-prime product just above SIEVE_MAX exercising Pollard-Brent
    let nbig3 = 1_000_003u128 * 1_000_033 * 1_000_037;
    assert!(nbig3 > SIEVE_MAX as u128);
    assert!(omega_gt_k(nbig3, &cfg2, &[]));
    println!("  PASS: Pollard path 3-prime (>5000) true and 2-prime false");

    // 6. known witnesses
    let cfg_k7 = {
        let bases = bases_for_k(7);
        let mut trial = trial_primes(5000);
        trial.retain(|&p| p > *bases.last().unwrap());
        EngineCfg { k: 7, bases, trial_tail: trial, killer: next_primorial(7) }
    };
    assert!(!omega_gt_k(9_699_689u128, &cfg_k7, &om) || om[9_699_689usize] <= 7);
    assert!(omega_gt_k(9_699_690u128, &cfg_k7, &om));
    assert!(om[9_699_690usize] == 8);
    let cfg_k2 = {
        let bases = bases_for_k(2);
        let mut trial = trial_primes(5000);
        trial.retain(|&p| p > *bases.last().unwrap());
        EngineCfg { k: 2, bases, trial_tail: trial, killer: next_primorial(2) }
    };
    assert!(omega_gt_k(4378u128, &cfg_k2, &[]));
    assert!(!omega_gt_k(4374u128, &cfg_k2, &[]));
    println!("  PASS: known witnesses 9699690 (omega=8), 4378/4374");
    println!("ALL SELFTESTS PASS");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("selftest");
    match mode {
        "selftest" => selftest(),
        "run" => {
            if args.len() < 5 {
                eprintln!("usage: erdos891_sweep run <k> <exp10> <out.json> [threads]");
                std::process::exit(2);
            }
            let k: u32 = args[2].parse().expect("k");
            let exp10: u32 = args[3].parse().expect("exp10");
            let out = args[4].clone();
            let threads: usize = args
                .get(5)
                .map(|s| s.parse().expect("threads"))
                .unwrap_or_else(|| thread::available_parallelism().map(|n| n.get()).unwrap_or(4));
            run_sweep(k, exp10, threads, Some(out));
        }
        _ => {
            eprintln!("usage: erdos891_sweep selftest | run <k> <exp10> <out.json> [threads]");
            std::process::exit(2);
        }
    }
}
