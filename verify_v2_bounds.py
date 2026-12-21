"""
Deterministic v2 verification script for Theorem 2 (k = 2, L = 15,120) and
Theorem 3 (k = 3, L = 240) of Erdős Problem #891.

Uses multiprocessing across available CPU cores for the k = 2 CRT phase.
Python 3.9+ standard library only.
"""

from __future__ import annotations

import math
import os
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


def verify_theorem2_k2_15120(q_bound: int = 200_000, r_max: int = 100_000) -> None:
    L = 15_120
    t0 = time.perf_counter()
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 5 and pow(2, L, q) == 1 and pow(3, L, q) == 1]
    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    assert odd_r == [3, 5, 7]
    assert len(qs) == 41

    offsets = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]
    req = {-5: 3, -4: 2, -3: 2, -2: 2, -1: 3, 1: 3, 2: 2, 3: 2, 4: 2, 5: 3}
    total = L * L
    killed = array("H", [0]) * total
    workers = min(os.cpu_count() or 4, len(offsets))
    print(f"=== Theorem 2: k=2, L={L} ({total} cells), {len(qs)} CRT primes, {workers} workers ===", flush=True)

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
    print(f"  surv={surv}/{total} = {frac_mod_L:.8f} | tail={tail:.8f} | "
          f"TOTAL<={final_frac:.8f} (elim={(1-final_frac)*100:.2f}%) | "
          f"B_2(X)<={coeff:.6f}*(ln X)^2 [{time.perf_counter()-t0:.1f}s]", flush=True)
    assert surv == 85_823_472 and total == 228_614_400
    assert coeff < 1.39044


def verify_theorem3_k3_240(q_bound: int = 200_000, r_max: int = 100_000) -> None:
    L = 240
    t0 = time.perf_counter()
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 7 and pow(2, L, q) == 1 and pow(3, L, q) == 1 and pow(5, L, q) == 1]
    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    assert odd_r == [3, 5]
    key_offsets = [-24, -20, -18, -15, -12, -10, -6, 6, 10, 12, 15, 18, 20, 24]
    total = L * L * L
    L2 = L * L
    killed = array("H", [0]) * total
    print(f"\n=== Theorem 3: k=3, L={L} ({total} cells), {len(qs)} CRT primes: {qs} ===", flush=True)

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
            a_off = a * L2
            for b in range(b0, L, step):
                base = a_off + b * L
                for ce in range(c0, L, step):
                    killed[base + ce] |= bits

    mark3(0, 1, 1, 2, 1 << 3)  # -15
    mark3(1, 0, 1, 2, 1 << 5)  # -10
    mark3(1, 1, 0, 2, 1 << 6)  # -6
    for r in odd_r:
        mark3(0, 1, 1, r, (1 << 3) | (1 << 10))  # +-15
        mark3(1, 0, 1, r, (1 << 5) | (1 << 8))   # +-10
        mark3(1, 1, 0, r, (1 << 6) | (1 << 7))   # +-6

    win_masks = []
    for n in range(-29, 1):
        hi = n + 29
        wm = 0
        for t_idx, t in enumerate(key_offsets):
            if n <= t <= hi:
                wm |= 1 << t_idx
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
    print(f"  surv={surv}/{total} = {frac_mod_L:.8f} | tail={tail:.8f} | "
          f"TOTAL<={final_frac:.8f} (elim={(1-final_frac)*100:.2f}%) | "
          f"B_3(X)<={coeff:.6f}*(ln X)^3 (vs naive {naive:.6f}) [{time.perf_counter()-t0:.1f}s]", flush=True)
    assert surv == 9_746_488 and total == 13_824_000
    assert coeff < 2.83574


def main() -> None:
    verify_theorem2_k2_15120()
    verify_theorem3_k3_240()
    print("\n*** THEOREMS 2 AND 3 (v2) VERIFIED ***")


if __name__ == "__main__":
    main()
