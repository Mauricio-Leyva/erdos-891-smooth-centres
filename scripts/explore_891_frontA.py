"""
Front A empirical test for Erdős #891, k=2: the (S_{-1}) hypothesis.

Provable reduction (see FRONT_A_891.md, corrected 2026-12-21):
    B_2(X) <= D(X) + 5*M(X+5)          (Lemma A1)
    B_2(X) <= 6*M(X+6)                 (Corollary A1b, diagonal absorbed)
where D(X) = # centres c = 2^a 3^b (a,b >= 1) with omega(x) <= 2 for all
x in [c, c+6)  (diagonal bad starts n = c), and
    M(Y) = # {(a,b): a,b >= 1, 2^a 3^b <= Y, omega(2^a 3^b - 1) <= 2}.
(S_{-1}):  M(X) = o((ln X)^2)  =>  B_2(X) = o((ln X)^2).

This script enumerates ALL 3-smooth centres up to X and factors c-1 exactly
(trial division + Pollard-Brent + Miller-Rabin), measuring:
  * M(X)      : centres with omega(c-1) <= 2        (the reduction's hypothesis)
  * N_{-1}(X) : centres with c-1 a PRIME POWER      (stronger variant)
  * D(X)      : centres that are bad starts of themselves (omega(x) <= 2 for all
                x in [c, c+6))
  * trend of M(X)/simplex(X), simplex(X) = (ln X)^2 / (2 ln2 ln3)

Usage: python explore_891_frontA.py [X1 X2 ...]   (default: 1e12 1e15 1e18)
Stdlib only. Single-threaded on purpose (shares the box with the CRT battery).
"""

from __future__ import annotations

import math
import random
import sys
import time

# ---------- exact factorisation toolkit ----------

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
        # retry with new params


def factorize(n: int) -> dict[int, int]:
    """Full prime factorisation with multiplicity."""
    f: dict[int, int] = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    # trial division up to 10^5
    d = 49
    lim = 100_000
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
    # remaining n has no factor <= 10^5; factor with Pollard-Brent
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


def is_prime_power(n: int) -> bool:
    if n < 2:
        return False
    f = factorize(n)
    return len(f) == 1


# ---------- the measurement ----------

def measure(X: int) -> None:
    t0 = time.perf_counter()
    lnX = math.log(X)
    simplex = lnX * lnX / (2.0 * math.log(2) * math.log(3))
    centres: list[int] = []
    # CORRECTED 2026-12-21: centres are c = 2^a 3^b with a >= 1 AND b >= 1
    # (multiples of 6).  The old filter `q >= 6` wrongly admitted pure powers
    # of 2 (8, 16, 32, ...), whose c-1 = 2^a-1 is ~1,3 mod 6 (not 5 mod 6)
    # and whose Mersenne primes (omega = 1) inflated the lower tail.
    pw = 2
    while pw <= X:
        q = pw * 3  # b >= 1  =>  q = 2^a 3^b >= 6 automatically
        while q <= X:
            centres.append(q)
            q *= 3
        pw *= 2
    n_centres = len(centres)
    m_le2 = 0
    n_primepower = 0
    omega_hist: dict[int, int] = {}
    hard = 0
    for i, c in enumerate(centres):
        w = omega(c - 1)
        omega_hist[w] = omega_hist.get(w, 0) + 1
        if w <= 2:
            m_le2 += 1
            if is_prime_power(c - 1):
                n_primepower += 1
        if (i + 1) % 200 == 0:
            print(
                f"    {i + 1}/{n_centres} centres [{time.perf_counter() - t0:.0f}s]",
                flush=True,
            )
    # diagonal bad starts: omega(x) <= 2 for ALL x in [c, c+6)
    diag = 0
    for c in centres:
        ok = True
        for x in range(c, c + 6):
            if omega(x) > 2:
                ok = False
                break
        if ok:
            diag += 1
    print(f"X = 1e{int(round(math.log10(X)))}  ({X:,})")
    print(f"  centres (a,b >= 1, c <= X):        {n_centres:,}  (simplex ~ {simplex:,.0f})")
    print(f"  M(X) = # omega(c-1) <= 2:          {m_le2:,}  = {m_le2 / simplex:.6f} x simplex")
    print(f"  N_-1(X) = # c-1 prime power:       {n_primepower:,}")
    print(f"  D(X) = diagonal bad starts:        {diag}")
    print(f"  omega(c-1) histogram:              {dict(sorted(omega_hist.items()))}")
    print(f"  [{time.perf_counter() - t0:.0f}s]")


def main() -> None:
    random.seed(891)
    xs = [int(float(a) * 10 ** 12) if "." in a else int(a) for a in sys.argv[1:]]
    if not xs:
        xs = [10**12, 10**15, 10**18]
    for X in xs:
        measure(X)
    print("*** FRONT A (S_-1) EMPIRICAL TEST DONE ***")


if __name__ == "__main__":
    main()
