"""
Unified verification script for all theoretical density bounds on
Erdős Problem #891 (standard library only, Python 3.9+):

- Theorem 1: Zsigmondy exclusion products prod_{3 <= r <= 10^5} (1 - k/r^k) for k = 2..6.
- Theorem 2 (k = 2, P_2 = 6,  L = 15120): exact 2D CRT+Zsigmondy sieve (41 primes).
- Theorem 3 (k = 3, P_3 = 30, L = 240):   exact 3D CRT+Zsigmondy sieve (8 primes).
- Theorem 4 (k = 4, P_4 = 210, L = 60):   exact 4D CRT+Zsigmondy sieve (4 primes).

Usage:
    python3 verify_bounds.py          # verifies all four theorems (~4.5 min on 10+ cores)
    python3 verify_bounds.py --quick  # skips k=2 L=15120 (~50 s)
"""

from __future__ import annotations

import math
import os
import sys
import time
from array import array
from concurrent.futures import ProcessPoolExecutor


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]


def verify_theorem1(r_max: int = 100_000) -> None:
    print("=== Theorem 1: Truncated Zsigmondy products (3 <= r <= 10^5) ===", flush=True)
    primes = sieve_primes(r_max)
    odd_primes = [r for r in primes if r >= 3]
    for k in range(2, 7):
        prod = 1.0
        for r in odd_primes:
            prod *= 1.0 - k / (r ** k)
        P_k = math.prod(primes[:k])
        naive = P_k / (math.factorial(k) * math.prod(math.log(p) for p in primes[:k]))
        print(
            f"  k={k} (P_{k}={P_k:>5}): naive={naive:>9.5f} | "
            f"factor<={prod:.6f} (elim>={(1 - prod) * 100:5.2f}%) | "
            f"bound<={naive * prod:>9.5f}",
            flush=True,
        )


def _k2_offset_worker(args: tuple[int, int, int, int, list[int]]) -> tuple[int, bytearray]:
    t_idx, t, need, L, qs = args
    total = L * L
    hits = bytearray(total)
    for q in qs:
        target = (-t) % q
        p2_inv = [pow(pow(2, a, q), -1, q) for a in range(L)]
        pow3: dict[int, list[int]] = {}
        cur = 1
        for b in range(L):
            pow3.setdefault(cur, []).append(b)
            cur = (cur * 3) % q
        for a in range(L):
            bs = pow3.get((target * p2_inv[a]) % q)
            if bs:
                base = a * L
                for b in bs:
                    hits[base + b] += 1
    out = bytearray(total)
    for i in range(total):
        if hits[i] >= need:
            out[i] = 1
    return t_idx, out


def verify_theorem2_k2(q_bound: int = 200_000, r_max: int = 100_000) -> None:
    L = 15_120
    t0 = time.perf_counter()
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 5 and pow(2, L, q) == 1 and pow(3, L, q) == 1]
    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    assert odd_r == [3, 5, 7] and len(qs) == 41

    offsets = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]
    req = {-5: 3, -4: 2, -3: 2, -2: 2, -1: 3, 1: 3, 2: 2, 3: 2, 4: 2, 5: 3}
    total = L * L
    killed = array("H", [0]) * total
    workers = min(os.cpu_count() or 4, len(offsets))
    print(f"\n=== Theorem 2: k=2, L={L} ({total} cells), {len(qs)} CRT primes, {workers} workers ===", flush=True)

    tasks = [(t_idx, t, req[t], L, qs) for t_idx, t in enumerate(offsets)]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for t_idx, mask_bytes in ex.map(_k2_offset_worker, tasks):
            bit = 1 << t_idx
            for i in range(total):
                if mask_bytes[i]:
                    killed[i] |= bit

    BIT_M4, BIT_M3, BIT_M2, BIT_M1 = 1 << 1, 1 << 2, 1 << 3, 1 << 4
    BIT_P1, BIT_P2, BIT_P3, BIT_P4 = 1 << 5, 1 << 6, 1 << 7, 1 << 8

    def mark_grid(a0: int, b0: int, step: int, bits: int) -> None:
        for a in range(a0, L, step):
            base = a * L
            for b in range(b0, L, step):
                killed[base + b] |= bits

    mark_grid(1, 0, 2, BIT_M2)
    mark_grid(0, 1, 2, BIT_M3)
    mark_grid(0, 0, 2, BIT_M4)
    mark_grid(0, 0, 4, BIT_M1)
    for r in odd_r:
        mark_grid(1, 0, r, BIT_M2 | BIT_P2)
        mark_grid(0, 1, r, BIT_M3 | BIT_P3)
        mark_grid(2, 0, r, BIT_M4 | BIT_P4)
        if L % (r * r) == 0:
            mark_grid(0, 0, r * r, BIT_M1 | BIT_P1)
        if L % (2 * r) == 0:
            mark_grid(0, 0, 2 * r, BIT_M1)
    for i in range(len(odd_r)):
        for j in range(i + 1, len(odd_r)):
            m = odd_r[i] * odd_r[j]
            if L % m == 0:
                mark_grid(0, 0, m, BIT_M1 | BIT_P1)

    win_masks = (
        0b0000011111,
        0b0000111110,
        0b0001111100,
        0b0011111000,
        0b0111110000,
        0b1111100000,
    )
    surv = sum(1 for km in killed if any((km & wm) == 0 for wm in win_masks))
    frac_mod_L = surv / total
    tail = 1.0
    for r in sieve_primes(r_max):
        if r >= 3 and L % r != 0:
            tail *= 1.0 - 2.0 / (r * r)
    final_frac = frac_mod_L * tail
    naive = 3.0 / (math.log(2) * math.log(3))
    coeff = naive * final_frac
    print(
        f"  surv={surv}/{total} = {frac_mod_L:.8f} | tail={tail:.8f} | "
        f"TOTAL<={final_frac:.8f} (elim={(1 - final_frac) * 100:.2f}%) | "
        f"B_2(X)<={coeff:.6f}*(ln X)^2 [{time.perf_counter() - t0:.1f}s]",
        flush=True,
    )
    assert surv == 85_823_472 and total == 228_614_400
    assert coeff < 1.39044


def verify_theorem3_k3(q_bound: int = 200_000, r_max: int = 100_000) -> None:
    L = 240
    t0 = time.perf_counter()
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 7 and all(pow(p, L, q) == 1 for p in (2, 3, 5))]
    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    assert odd_r == [3, 5] and qs == [7, 11, 13, 17, 31, 41, 61, 241]
    key_offsets = [-24, -20, -18, -15, -12, -10, -6, 6, 10, 12, 15, 18, 20, 24]
    total = L ** 3
    L2 = L * L
    killed = array("H", [0]) * total
    print(f"\n=== Theorem 3: k=3, L={L} ({total} cells), {len(qs)} CRT primes ===", flush=True)

    q_tables = []
    for q in qs:
        p2 = [pow(2, a, q) for a in range(L)]
        p3 = [pow(3, b, q) for b in range(L)]
        pow5: dict[int, list[int]] = {}
        cur = 1
        for ce in range(L):
            pow5.setdefault(cur, []).append(ce)
            cur = (cur * 5) % q
        p23_inv = [pow((p2[a] * p3[b]) % q, -1, q) for a in range(L) for b in range(L)]
        q_tables.append((q, p23_inv, pow5))

    for t_idx, t in enumerate(key_offsets):
        hits = bytearray(total)
        for q, p23_inv, pow5 in q_tables:
            target = (-t) % q
            for ab in range(L2):
                cs = pow5.get((target * p23_inv[ab]) % q)
                if cs:
                    base = ab * L
                    for ce in cs:
                        hits[base + ce] += 1
        bit = 1 << t_idx
        for i in range(total):
            if hits[i] >= 2:
                killed[i] |= bit

    def mark3(a0: int, b0: int, c0: int, step: int, bits: int) -> None:
        for a in range(a0, L, step):
            ao = a * L2
            for b in range(b0, L, step):
                base = ao + b * L
                for ce in range(c0, L, step):
                    killed[base + ce] |= bits

    mark3(0, 1, 1, 2, 1 << 3)
    mark3(1, 0, 1, 2, 1 << 5)
    mark3(1, 1, 0, 2, 1 << 6)
    for r in odd_r:
        mark3(0, 1, 1, r, (1 << 3) | (1 << 10))
        mark3(1, 0, 1, r, (1 << 5) | (1 << 8))
        mark3(1, 1, 0, r, (1 << 6) | (1 << 7))

    win_masks = []
    for n in range(-29, 1):
        hi = n + 29
        wm = 0
        for ti, t in enumerate(key_offsets):
            if n <= t <= hi:
                wm |= 1 << ti
        win_masks.append(wm)
    uniq = sorted(set(win_masks))
    minimal = [m for m in uniq if not any((m & o) == o and m != o for o in uniq)]

    surv = sum(1 for km in killed if any((km & wm) == 0 for wm in minimal))
    frac_mod_L = surv / total
    tail = 1.0
    for r in sieve_primes(r_max):
        if r >= 3 and L % r != 0:
            tail *= 1.0 - 3.0 / (r ** 3)
    final_frac = frac_mod_L * tail
    naive = 30.0 / (6.0 * math.log(2) * math.log(3) * math.log(5))
    coeff = naive * final_frac
    print(
        f"  surv={surv}/{total} = {frac_mod_L:.8f} | tail={tail:.8f} | "
        f"TOTAL<={final_frac:.8f} (elim={(1 - final_frac) * 100:.2f}%) | "
        f"B_3(X)<={coeff:.6f}*(ln X)^3 (vs naive {naive:.6f}) [{time.perf_counter() - t0:.1f}s]",
        flush=True,
    )
    assert surv == 9_746_488 and total == 13_824_000
    assert coeff < 2.83574


def verify_theorem4_k4(q_bound: int = 200_000, r_max: int = 100_000) -> None:
    L = 60
    t0 = time.perf_counter()
    primes = sieve_primes(q_bound)
    bp = (2, 3, 5, 7)
    P = 210
    qs = [q for q in primes if q >= 11 and all(pow(p, L, q) == 1 for p in bp)]
    assert qs == [11, 13, 31, 61]
    key_offsets = sorted(
        {s * m for s in (30, 42, 70, 105) for m in range(1, P // s) if s * m < P}
        | {-s * m for s in (30, 42, 70, 105) for m in range(1, P // s) if s * m < P}
    )
    assert len(key_offsets) == 26
    L2, L3, total = L * L, L ** 3, L ** 4
    killed = array("I", [0]) * total
    print(f"\n=== Theorem 4: k=4, L={L} ({total} cells), {len(qs)} CRT primes: {qs} ===", flush=True)

    q_tabs = []
    for q in qs:
        p = [[pow(base, e, q) for e in range(L)] for base in bp]
        pow7: dict[int, list[int]] = {}
        cur = 1
        for d in range(L):
            pow7.setdefault(cur, []).append(d)
            cur = (cur * 7) % q
        inv235 = [
            pow((p[0][a] * p[1][b] * p[2][c]) % q, -1, q)
            for a in range(L)
            for b in range(L)
            for c in range(L)
        ]
        q_tabs.append((q, inv235, pow7))

    for t_idx, t in enumerate(key_offsets):
        hits = bytearray(total)
        for q, inv235, pow7 in q_tabs:
            tgt = (-t) % q
            for abc in range(L3):
                ds = pow7.get((tgt * inv235[abc]) % q)
                if ds:
                    base = abc * L
                    for d in ds:
                        hits[base + d] += 1
        bit = 1 << t_idx
        for i in range(total):
            if hits[i] >= 2:
                killed[i] |= bit

    idx_map = {t: i for i, t in enumerate(key_offsets)}

    def mark4(a0: int, b0: int, c0: int, d0: int, step: int, bits: int) -> None:
        for a in range(a0, L, step):
            ao = a * L3
            for b in range(b0, L, step):
                abo = ao + b * L2
                for c in range(c0, L, step):
                    base = abo + c * L
                    for d in range(d0, L, step):
                        killed[base + d] |= bits

    for j, s in enumerate((105, 70, 42, 30)):
        bm = 1 << idx_map[-s]
        bp_b = 1 << idx_map[s]
        st = [1, 1, 1, 1]
        st[j] = 0
        mark4(st[0], st[1], st[2], st[3], 2, bm)
        for r in (3, 5):
            mark4(st[0], st[1], st[2], st[3], r, bm | bp_b)

    win_masks = []
    for n in range(-(P - 1), 1):
        hi = n + P - 1
        wm = 0
        for ti, t in enumerate(key_offsets):
            if n <= t <= hi:
                wm |= 1 << ti
        win_masks.append(wm)
    uniq = sorted(set(win_masks))
    minimal = [m for m in uniq if not any((m & o) == o and m != o for o in uniq)]

    surv = sum(1 for km in killed if any((km & wm) == 0 for wm in minimal))
    frac_mod_L = surv / total
    tail = 1.0
    for r in sieve_primes(r_max):
        if r >= 3 and L % r != 0:
            tail *= 1.0 - 4.0 / (r ** 4)
    final_frac = frac_mod_L * tail
    naive = 210.0 / (24.0 * math.prod(math.log(x) for x in bp))
    coeff = naive * final_frac
    print(
        f"  surv={surv}/{total} = {frac_mod_L:.8f} | tail={tail:.8f} | "
        f"TOTAL<={final_frac:.8f} (elim={(1 - final_frac) * 100:.2f}%) | "
        f"B_4(X)<={coeff:.6f}*(ln X)^4 (vs naive {naive:.6f}) [{time.perf_counter() - t0:.1f}s]",
        flush=True,
    )
    assert surv == 11_623_180 and total == 12_960_000
    assert coeff < 3.28330


def main() -> None:
    quick = "--quick" in sys.argv
    verify_theorem1()
    if not quick:
        verify_theorem2_k2()
    verify_theorem3_k3()
    verify_theorem4_k4()
    print("\n*** ALL UNIFIED THEORETICAL BOUNDS VERIFIED ***", flush=True)


if __name__ == "__main__":
    main()
