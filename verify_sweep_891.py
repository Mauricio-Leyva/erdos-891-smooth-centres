"""
Multi-core certified smooth-centre sweep for Erdős Problem #891:
- k=2 (P_2=6)      up to 10^300  (deterministic <= 3.317e24; probable-prime above)
- k=3 (P_3=30)     up to 10^40   (deterministic <= 3.317e24; probable-prime above)
- k=4 (P_4=210)    up to 10^24   (100% deterministic, bases <= 71 > 41)
- k=5 (P_5=2310)   up to 10^16   (100% deterministic)
- k=6 (P_6=30030)  up to 10^12   (100% deterministic)

Standard library only (Python 3.9+).
"""

from __future__ import annotations

import math
import os
import time
from concurrent.futures import ProcessPoolExecutor


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]


TRIAL_PRIMES = sieve_primes(5000)
SMALL_EXP_PRIMES = sieve_primes(400)


def is_probable_prime(n: int) -> bool:
    """Miller-Rabin with the first 20 prime bases (2..71). The first 13 bases
    (<= 41) are already deterministic below psi_13 = 3317044064679887385961981
    (arXiv:1509.00864, Theorem 1.1); 20 bases are strictly stronger."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def iroot_exact(n: int, e: int) -> int | None:
    if e == 2:
        r = math.isqrt(n)
        return r if r * r == n else None
    bits = n.bit_length()
    hi = 1 << ((bits + e - 1) // e)
    lo = 1 << ((bits - 1) // e)
    if lo < 2:
        lo = 2
    while lo <= hi:
        mid = (lo + hi) >> 1
        p = mid ** e
        if p == n:
            return mid
        if p < n:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def base_if_prime_power(q: int) -> int | None:
    """
    Return prime p if q = p^a (a >= 1); return None if omega(q) >= 2.
    Precondition: all prime factors of q exceed 5000 (enforced by omega_gt_k)
    and log_{5003}(q) < 400 (satisfied comfortably for q <= 10^1400; for
    q <= 10^300 the maximum exponent is 81 < 397).
    """
    if q < 2:
        return None
    while True:
        if is_probable_prime(q):
            return q
        bl = q.bit_length()
        # Safe upper bound on exponent given smallest prime factor >= 5003 (log2(5003) > 12.28)
        max_exp = bl // 12 + 1
        assert max_exp <= SMALL_EXP_PRIMES[-1], f"Increase SMALL_EXP_PRIMES for bit_length={bl}"
        reduced = False
        for e in SMALL_EXP_PRIMES:
            if e > max_exp:
                break
            r = iroot_exact(q, e)
            if r is not None:
                q = r
                reduced = True
                break
        if not reduced:
            return None


def pollard_brent(n: int, max_iters: int = 200_000) -> int | None:
    if (n & 1) == 0:
        return 2
    for c in (1, 3, 5, 7, 11, 13, 17, 19):
        y, m = 2, 128
        g, r, q = 1, 1, 1
        ys = x = 2
        iters = 0
        while g == 1 and iters < max_iters:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1 and iters < max_iters:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                    iters += 1
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    return None


def omega_gt_k(x: int, k: int, base_primes: tuple[int, ...]) -> bool | None:
    """Return True if omega(x) > k, False if omega(x) <= k, None if unresolved."""
    if x <= 1:
        return False
    count = 0
    n = x
    for p in base_primes:
        if n % p == 0:
            count += 1
            if count > k:
                return True
            while n % p == 0:
                n //= p
    if n == 1:
        return False
    p_min = base_primes[-1]
    for p in TRIAL_PRIMES:
        if p <= p_min:
            continue
        if p * p > n:
            break
        if n % p == 0:
            count += 1
            if count > k:
                return True
            while n % p == 0:
                n //= p
    if n == 1:
        return False
    if count >= k:
        return True
    if count == k - 1:
        return base_if_prime_power(n) is None
    bp = base_if_prime_power(n)
    if bp is not None:
        return (count + 1) > k
    if count + 2 > k:
        return True
    need = k - count + 1
    found: set[int] = set()
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        bp_m = base_if_prime_power(m)
        if bp_m is not None:
            found.add(bp_m)
            if len(found) >= need:
                return True
            continue
        d = pollard_brent(m)
        if d is None:
            return None
        stack.append(d)
        stack.append(m // d)
    return len(found) >= need


def build_offset_order(k: int, base_primes: tuple[int, ...], P: int) -> list[int]:
    items = []
    for t in range(1, P):
        g = math.gcd(t, P)
        sh = sum(1 for p in base_primes if g % p == 0)
        items.append((-sh, t, t))
        items.append((-sh, t, -t))
    items.sort()
    return [t for _, _, t in items]


def check_centre(c: int, k: int, base_primes: tuple[int, ...], P: int, order: list[int]):
    lo = max(1, c - P + 1)
    hi = c + P - 1
    if hi - lo + 1 < P:
        return [], False
    unresolved = False
    for t in order:
        x = c + t
        if x < lo or x > hi:
            continue
        res = omega_gt_k(x, k, base_primes)
        if res is True:
            if t > 0:
                hi = x - 1
            else:
                lo = x + 1
            if hi - lo + 1 < P:
                return [], False
        elif res is None:
            unresolved = True
    n_lo = lo
    n_hi = min(c, hi - P + 1)
    if n_lo <= n_hi:
        return list(range(n_lo, n_hi + 1)), unresolved
    return [], False


def gen_smooth_multiples(primes: tuple[int, ...], limit: int) -> list[int]:
    P = math.prod(primes)
    if P > limit:
        return []
    out = [P]
    for p in primes:
        new_items = []
        for x in out:
            v = x * p
            while v <= limit:
                new_items.append(v)
                v *= p
        out.extend(new_items)
    out.sort()
    return out


def _worker(args):
    chunk, k, base_primes, P, order = args
    bads = []
    unres = []
    for c in chunk:
        b, u = check_centre(c, k, base_primes, P, order)
        for n in b:
            bads.append((n, c))
        if u and b:
            unres.append((c, b))
    return bads, unres


def run_sweep(k: int, base_primes: tuple[int, ...], exp10: int, workers: int) -> dict:
    limit = 10 ** exp10
    P = math.prod(base_primes)
    order = build_offset_order(k, base_primes, P)
    t0 = time.perf_counter()
    centres = gen_smooth_multiples(base_primes, limit)
    t1 = time.perf_counter()
    print(
        f"\n=== k={k} (P_{k}={P}), limit=10^{exp10} | "
        f"{len(centres)} smooth centres ({t1 - t0:.2f}s) ===",
        flush=True,
    )
    chunk_size = max(1, (len(centres) + workers * 12 - 1) // (workers * 12))
    chunks = [
        (centres[i : i + chunk_size], k, base_primes, P, order)
        for i in range(0, len(centres), chunk_size)
    ]
    bads = []
    unres = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for b, u in ex.map(_worker, chunks):
            bads.extend(b)
            unres.extend(u)
    bads.sort()
    t2 = time.perf_counter()
    last_n = bads[-1][0] if bads else None
    last_c = bads[-1][1] if bads else None
    print(
        f"Done in {t2 - t1:.2f}s | bad_starts={len(bads)} | "
        f"distinct_centres={len({c for _, c in bads})} | "
        f"unresolved={len(unres)} | last_n={last_n} (centre={last_c})",
        flush=True,
    )
    assert len(unres) == 0, f"Unresolved centres encountered: {unres[:5]}"
    return {
        "k": k,
        "P": P,
        "exp10": exp10,
        "centres": len(centres),
        "bad_count": len(bads),
        "distinct_bad_centres": len({c for _, c in bads}),
        "last_n": last_n,
        "last_c": last_c,
        "unresolved": len(unres),
    }


def main() -> None:
    workers = os.cpu_count() or 4
    print(f"Using {workers} worker processes.")
    specs = [
        (2, (2, 3), 300),
        (3, (2, 3, 5), 40),
        (4, (2, 3, 5, 7), 24),
        (5, (2, 3, 5, 7, 11), 16),
        (6, (2, 3, 5, 7, 11, 13), 12),
    ]
    for k, primes, exp10 in specs:
        run_sweep(k, primes, exp10, workers)
    print("\n*** ALL SWEEPS COMPLETE WITH ZERO UNRESOLVED CENTRES ***")


if __name__ == "__main__":
    main()
