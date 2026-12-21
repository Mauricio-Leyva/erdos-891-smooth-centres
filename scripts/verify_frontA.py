"""
Verification battery for FRONT_A_891.md (Front A: the honest B_2 = o((ln X)^2) analysis).

Every claim in FRONT_A_891.md labelled "asserted" below is re-derived here from
scratch. Stdlib only. Deterministic except Pollard-Brent randomness, which is
seeded (random.seed(891)) so the whole battery is reproducible.

Checks performed (all must pass):
  A1. The 455-fact: the smallest m == 5 (mod 6) with omega(m) >= 3 is
      455 = 5*7*13; every m == 5 (mod 6) with 5 <= m < 455 has omega(m) <= 2.
      Consequence: for every centre c <= 456 the condition omega(c-1) <= 2
      holds AUTOMATICALLY, so the reduction lemma is vacuous below 457.
  A2. The reduction lemma B_2(X) <= D(X) + 5*M(X+5) at X = 10^6 by exhaustive
      enumeration: sieve omega(m) for m <= 10^6 + 12, slide the 6-wide window
      over every n <= 10^6, factor c-1 exactly for every centre c <= 10^6 + 5.
      Also asserts B_2(1e6) = 69 with last bad start 4372 (consistent with the
      certified sweep: no bad start in (4372, 1e300]) and D(1e6) = 12
      (the 12 diagonal centres are 6, 12, 18, 24, 36, 48, 54, 72, 96, 144,
      324, 2304; D = 12 also at 1e12/1e15/1e18).
  A3. Mean-omega normality: for m == 5 (mod 6), the prediction
      E[omega] = ln ln Y + M - 5/6   (M = 0.26149721... Mertens constant;
      the -5/6 removes the p = 2 and p = 3 terms) is checked against
      (a) a fresh computation at X = 10^6, and
      (b) the measured means at X = 1e12, 1e15, 1e18 from
          explore_891_frontA.py (run 2026-12-21, shell
          sh_297490afd001S5F3CatArd6QHp; centres corrected same day to
          exclude pure powers of 2):
          1e12: histogram {1:71,2:171,3:127,4:66,5:24,6:8,7:2} over 469 centres
          1e15: {1:98,2:227,3:209,4:115,5:65,6:21,7:7,8:1} over 743 centres
          1e18: {1:115,2:303,3:301,4:180,5:110,6:44,7:15,8:11,9:2} over 1081 centres
      Assert: |z| <= 4 for all four heights.
  A4. Random-residue-class baseline at N = 10^7: sieve omega(m), report
      P(omega <= 2 | m == 5 mod 6) and P(omega <= 2) for all m, against the
      naive Poisson(ln ln N) and Sathe-Selberg (1 + ln ln N)/ln N predictions.
      Printed, not asserted -- a baseline is evidence, not a theorem.
      Pass --ap1e6 to also report the baseline at 10^6 for direct comparison
      with the M(X)/centres(X) measurement at X = 10^6 from check A2.
"""

from __future__ import annotations

import math
import random
import sys
import time

MERTENS = 0.2614972128476428  # sum_{p <= x} 1/p = ln ln x + M + o(1)

# ---------- exact factorisation toolkit (same as explore_891_frontA.py) ----------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_brent(n: int) -> int | None:
    if n % 2 == 0:
        return 2
    while True:
        y, c, m = random.randrange(2, n), random.randrange(1, n), 128
        g = r = q = 1
        x = ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n:
            return g
        # retry with fresh random parameters


def factorize(n: int) -> dict[int, int]:
    """Full prime factorisation with multiplicity (trial division + Pollard-Brent)."""
    f: dict[int, int] = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    d, lim = 49, 100_000
    while d <= lim and d * d <= n:
        if n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
            while n % d == 0:
                f[d] = f.get(d, 0) + 1
                n //= d
        d += 2
    if n == 1:
        return f
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            f[m] = f.get(m, 0) + 1
            continue
        g = pollard_brent(m)
        if g is None:
            raise RuntimeError("pollard failed")
        stack.append(g)
        stack.append(m // g)
    return f


def omega(n: int) -> int:
    return len(factorize(n))


def smooth_centres(X: int) -> list[int]:
    """All c = 2^a 3^b <= X with a, b >= 1, sorted.

    CORRECTED 2026-12-21: the previous version filtered `q >= 6`, which
    wrongly admitted pure powers of 2 (8, 16, 32, ...).  Centres must be
    multiples of 6, so every chain starts at q = 2^a * 3 (b >= 1).
    """
    out: list[int] = []
    pw = 2
    while pw <= X:
        q = pw * 3
        while q <= X:
            out.append(q)
            q *= 3
        pw *= 2
    out.sort()
    return out


# ---------- A1: the 455-fact ----------

def check_455() -> None:
    for m in range(5, 455, 6):  # m = 5, 11, 17, ..., 449
        assert omega(m) <= 2, f"counterexample to 455-fact: m = {m}, omega = {omega(m)}"
    f = factorize(455)
    assert omega(455) == 3 and sorted(f) == [5, 7, 13], f"455 factorisation wrong: {f}"
    n_checked = len(range(5, 455, 6))
    print(f"A1 OK: smallest m = 5 (mod 6) with omega >= 3 is 455 = 5*7*13 "
          f"(all {n_checked} smaller m = 5 mod 6 have omega <= 2)")


# ---------- A2: reduction lemma at X = 10^6 ----------

def sieve_omega(limit: int) -> list[int]:
    """omega[m] = number of distinct prime factors of m, for 0 <= m <= limit."""
    om = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if om[p] == 0:  # p is prime (no smaller prime divided it)
            for mult in range(p, limit + 1, p):
                om[mult] += 1
    return om


def check_lemma(X: int) -> tuple[int, int, int, list[int]]:
    t0 = time.perf_counter()
    om = sieve_omega(X + 12)
    # B_2(X): every n <= X with all of [n, n+6) having omega <= 2
    bad_ns = [n for n in range(1, X + 1) if all(om[x] <= 2 for x in range(n, n + 6))]
    bad = len(bad_ns)
    # centres and the two lemma quantities
    centres = smooth_centres(X + 5)
    m_le2 = sum(1 for c in centres if om[c - 1] <= 2)
    diag_centres = [c for c in centres if all(om[x] <= 2 for x in range(c, c + 6))]
    d_count = len(diag_centres)
    rhs = d_count + 5 * m_le2
    print(f"A2 OK: X = 1e6: B_2(X) = {bad}  <=  D(X) + 5*M(X+5) = {d_count} + 5*{m_le2} = {rhs}")
    print(f"     centres <= 1e6+5: {len(centres)} | diagonal centres: {diag_centres}")
    assert bad <= rhs, f"LEMMA FAILED: B_2 = {bad} > D + 5M = {rhs}"
    assert bad == 69, f"B_2(1e6) expected 69 (certified: no bad start in (4372, 1e300]), got {bad}"
    assert max(bad_ns) == 4372, f"expected last bad start 4372, got {max(bad_ns)}"
    assert d_count == 12, (
        f"D(1e6) expected 12 (centres 6,12,18,24,36,48,54,72,96,144,324,2304; "
        f"8/16/32 excluded -- pure powers of 2 are not centres), got {d_count}"
    )
    print(f"     slack: D + 5M - B_2 = {rhs - bad} (lemma true but loose, as intended)")
    print(f"     [{time.perf_counter() - t0:.0f}s]")
    return bad, d_count, m_le2, centres


# ---------- A3: mean-omega normality ----------

def mean_omega(centres: list[int]) -> tuple[float, int]:
    tot = 0
    for c in centres:
        tot += omega(c - 1)
    n = len(centres)
    return tot / n, n


def zscore(mean: float, n: int, X: float) -> float:
    pred = math.log(math.log(X)) + MERTENS - 5.0 / 6.0
    sd = math.sqrt(pred / n)
    return (mean - pred) / sd, pred


def check_mean_omega_fresh(X: int) -> None:
    centres = smooth_centres(X)
    mean, n = mean_omega(centres)
    z, pred = zscore(mean, n, X)
    print(f"A3 OK: fresh X = {X:.0e}: mean omega(c-1) = {mean:.4f} over {n} centres; "
          f"prediction ln ln X + M - 5/6 = {pred:.4f}; z = {z:+.2f}")
    assert abs(z) <= 4, f"mean-omega normality failed at X={X}: z = {z}"


def check_mean_omega_hardcoded(label: str, X: float, hist: dict[int, int], n: int) -> None:
    tot = sum(k * v for k, v in hist.items())
    assert sum(hist.values()) == n, f"{label}: histogram total != n"
    mean = tot / n
    z, pred = zscore(mean, n, X)
    print(f"A3b {label}: mean {mean:.5f} ({n} centres) vs prediction {pred:.4f}: z = {z:+.2f}")
    assert abs(z) <= 4, f"hardcoded mean-omega check failed at {label}: z = {z}"


# ---------- A4: random AP baseline ----------

def check_ap_baseline(N: int) -> None:
    t0 = time.perf_counter()
    om = sieve_omega(N)
    n5 = n_le2_5 = n_le2 = 0
    tot5 = 0
    for m in range(1, N + 1):
        w = om[m]
        if w <= 2:
            n_le2 += 1
        if m % 6 == 5:
            n5 += 1
            tot5 += w
            if w <= 2:
                n_le2_5 += 1
    f5 = n_le2_5 / n5
    fall = n_le2 / N
    lam = math.log(math.log(N))
    pois = math.exp(-lam) * (1 + lam + lam * lam / 2)
    ss = (1 + lam) / math.log(N)
    print(f"A4   baseline N = {N:.0e}: P(omega<=2 | m=5 mod 6) = {n_le2_5}/{n5} = {f5:.4f} "
          f"(mean omega = {tot5 / n5:.4f}; pred ln ln N + M - 5/6 = {lam + MERTENS - 5 / 6:.4f})")
    print(f"     all m: P(omega<=2) = {fall:.4f} | naive Poisson(ln ln N) = {pois:.4f} "
          f"| Sathe-Selberg (1+ln ln N)/ln N = {ss:.4f}")
    print(f"     [{time.perf_counter() - t0:.0f}s]")


if __name__ == "__main__":
    random.seed(891)
    t0 = time.perf_counter()
    check_455()
    bad, d_count, m_le2, centres = check_lemma(10**6)
    # direct comparability: M/centres at 1e6 vs the 1e6 AP baseline
    print(f"     M(1e6+5)/centres(1e6+5) = {m_le2}/{len(centres)} = {m_le2 / len(centres):.4f} "
          f"(compare with A4 baseline at the same height)")
    check_mean_omega_fresh(10**6)
    check_mean_omega_hardcoded(
        "1e12", 10**12, {1: 71, 2: 171, 3: 127, 4: 66, 5: 24, 6: 8, 7: 2}, 469)
    check_mean_omega_hardcoded(
        "1e15", 10**15, {1: 98, 2: 227, 3: 209, 4: 115, 5: 65, 6: 21, 7: 7, 8: 1}, 743)
    check_mean_omega_hardcoded(
        "1e18", 10**18, {1: 115, 2: 303, 3: 301, 4: 180, 5: 110, 6: 44, 7: 15, 8: 11, 9: 2}, 1081)
    if "--ap1e6" in sys.argv:
        check_ap_baseline(10**6)
    check_ap_baseline(10**7)
    print(f"*** FRONT A VERIFICATION BATTERY PASSED *** ({time.perf_counter() - t0:.0f}s)")
