"""
Independent brute-force omega(x) audit (no smooth-centre reduction) for
Erdős Problem #891, verifying verify_sweep_891.py across small ranges and
directly certifying the final bad start for each k = 2, 3, 4, 5, 6.
"""

from __future__ import annotations

import math

from verify_sweep_891 import build_offset_order, check_centre, gen_smooth_multiples


def sieve_omega(limit: int) -> bytearray:
    om = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if om[p] == 0:
            for j in range(p, limit + 1, p):
                om[j] += 1
    return om


def brute_force_bad_starts(k: int, P: int, n_max: int) -> list[int]:
    om = sieve_omega(n_max + P)
    bad = []
    cnt_gt = sum(1 for x in range(1, 1 + P) if om[x] > k)
    if cnt_gt == 0:
        bad.append(1)
    for n in range(2, n_max + 1):
        if om[n - 1] > k:
            cnt_gt -= 1
        if om[n + P - 1] > k:
            cnt_gt += 1
        if cnt_gt == 0:
            bad.append(n)
    return bad


def verify_k(k: int, base_primes: tuple[int, ...], n_max: int) -> None:
    P = math.prod(base_primes)
    bf = brute_force_bad_starts(k, P, n_max)
    order = build_offset_order(k, base_primes, P)
    centres = gen_smooth_multiples(base_primes, n_max + P)
    fast = []
    for c in centres:
        b, u = check_centre(c, k, base_primes, P, order)
        assert not u, f"unresolved at c={c}"
        for n in b:
            if n <= n_max:
                fast.append(n)
    fast.sort()
    assert bf == fast, f"MISMATCH for k={k}: len(bf)={len(bf)}, len(fast)={len(fast)}"
    print(f"OK k={k} (P={P}, n <= {n_max}): {len(bf)} bad starts match exactly | last_n={bf[-1]}")


def verify_final_certificates() -> None:
    for k, base_primes, c, last_n in [
        (2, (2, 3), 4374, 4372),
        (3, (2, 3, 5), 8640, 8615),
        (4, (2, 3, 5, 7), 51030, 50841),
        (5, (2, 3, 5, 7, 11), 207900, 207900),
        (6, (2, 3, 5, 7, 11, 13), 2432430, 2404710),
    ]:
        P = math.prod(base_primes)
        om = sieve_omega(last_n + P + 2)
        window = [om[x] for x in range(last_n, last_n + P)]
        assert max(window) <= k
        assert om[last_n + P] > k
        assert last_n <= c < last_n + P
        print(
            f"OK cert k={k}: n={last_n} (c={c}), max_omega={max(window)} <= {k}, "
            f"omega({last_n + P})={om[last_n + P]} > {k}"
        )


def main() -> None:
    print("=== [1] Brute-force vs smooth-centre engine ===")
    verify_k(2, (2, 3), 10_000)
    verify_k(3, (2, 3, 5), 15_000)
    verify_k(4, (2, 3, 5, 7), 60_000)
    print("\n=== [2] Direct certificates for last bad starts (k=2..6) ===")
    verify_final_certificates()
    print("\n*** ALL AUDITS PASSED ***")


if __name__ == "__main__":
    main()
