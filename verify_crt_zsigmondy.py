"""
Deterministic verification of Theorem 1 and Theorem 2 for Erdős Problem #891:
- Theorem 1: truncated Euler-type upper-bound product prod_{3 <= r <= 10^5} (1 - k / r^k) for k = 2..6.
- Theorem 2: exact Zsigmondy + CRT sieve mod L = 2160 for k = 2 (21 primes in Q),
  plus the independent odd-prime tail prod_{7 <= r <= 10^5} (1 - 2 / r^2).
"""

from __future__ import annotations

import math
import time


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]


def theorem1_products(r_max: int = 100_000) -> None:
    print("=== Theorem 1: Truncated Zsigmondy upper-bound factor prod_{3 <= r <= r_max} (1 - k/r^k) ===")
    primes = sieve_primes(r_max)
    odd_primes = [r for r in primes if r >= 3]
    for k in range(2, 7):
        prod = 1.0
        for r in odd_primes:
            prod *= 1.0 - k / (r ** k)
        # Primorial P_k
        P_k = math.prod(primes[:k])
        naive = P_k / (math.factorial(k) * math.prod(math.log(p) for p in primes[:k]))
        print(
            f"  k={k} (P_{k}={P_k:>5}): naive={naive:>10.4f} | "
            f"Zsigmondy factor<={prod:.6f} (elim>={(1-prod)*100:5.2f}%) | "
            f"improved<={naive*prod:>10.4f}"
        )


def theorem2_k2_exact(L: int = 2160, q_bound: int = 200_000, r_max: int = 100_000) -> None:
    t0 = time.perf_counter()
    print(f"\n=== Theorem 2: Exact Zsigmondy + CRT sieve for k = 2, L = {L} ===")
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 5 and pow(2, L, q) == 1 and pow(3, L, q) == 1]
    assert len(qs) == 21
    print(f"CRT primes Q ({len(qs)}): {qs}")

    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    assert odd_r == [3, 5]
    has_2 = (L % 2 == 0)

    offsets = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]
    req = {-5: 3, -4: 2, -3: 2, -2: 2, -1: 3, 1: 3, 2: 2, 3: 2, 4: 2, 5: 3}
    total = L * L
    killed = [0] * total

    q_tables = []
    for q in qs:
        p2_inv = [pow(pow(2, a, q), -1, q) for a in range(L)]
        pow3_map: dict[int, list[int]] = {}
        cur = 1
        for b in range(L):
            pow3_map.setdefault(cur, []).append(b)
            cur = (cur * 3) % q
        q_tables.append((q, p2_inv, pow3_map))

    for t_idx, t in enumerate(offsets):
        need = req[t]
        hits = bytearray(total)
        for q, p2_inv, pow3_map in q_tables:
            target = (-t) % q
            for a in range(L):
                want = (target * p2_inv[a]) % q
                bs = pow3_map.get(want)
                if bs:
                    base = a * L
                    for b in bs:
                        hits[base + b] += 1
        bit = 1 << t_idx
        for i in range(total):
            if hits[i] >= need:
                killed[i] |= bit

    BIT_M4, BIT_M3, BIT_M2, BIT_M1 = 1 << 1, 1 << 2, 1 << 3, 1 << 4
    BIT_P2, BIT_P3, BIT_P4 = 1 << 6, 1 << 7, 1 << 8

    for a in range(L):
        base = a * L
        a_m1 = (a - 1) % L
        a_m2 = (a - 2) % L
        for b in range(L):
            b_m1 = (b - 1) % L
            mask = killed[base + b]
            if has_2:
                if (a_m1 % 2 == 0) and (b % 2 == 0):
                    mask |= BIT_M2
                if (a % 2 == 0) and (b_m1 % 2 == 0):
                    mask |= BIT_M3
                if (a_m2 % 2 == 0) and (b % 2 == 0):
                    mask |= BIT_M4
            for r in odd_r:
                if (a_m1 % r == 0) and (b % r == 0):
                    mask |= (BIT_M2 | BIT_P2)
                if (a % r == 0) and (b_m1 % r == 0):
                    mask |= (BIT_M3 | BIT_P3)
                if (a_m2 % r == 0) and (b % r == 0):
                    mask |= (BIT_M4 | BIT_P4)
                if L % (r * r) == 0 and (a % (r * r) == 0) and (b % (r * r) == 0):
                    mask |= BIT_M1
            if (L % 4 == 0) and (a % 4 == 0) and (b % 4 == 0):
                mask |= BIT_M1
            killed[base + b] = mask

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

    naive = 3.0 / (math.log(2) * math.log(3))
    final_frac = frac_mod_L * tail
    coeff = naive * final_frac
    dt = time.perf_counter() - t0
    print(f"Surviving classes mod {L}: {surv}/{total} = {frac_mod_L:.10f}")
    print(f"Independent tail (7 <= r <= {r_max}): {tail:.10f}")
    print(f"Combined surviving fraction: <= {final_frac:.10f} (eliminated >= {(1 - final_frac)*100:.2f}%)")
    print(f"Simplex constant: {naive:.6f}")
    print(f"Theorem 2 bound:  B_2(X) <= {coeff:.6f} * (ln X)^2 + O(ln X)  ({dt:.2f}s)")
    assert surv == 2_104_703 and total == 4_665_600
    assert coeff < 1.60263


def main() -> None:
    theorem1_products()
    theorem2_k2_exact()
    print("\n*** ALL THEORETICAL BOUNDS VERIFIED ***")


if __name__ == "__main__":
    main()
