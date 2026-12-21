"""
Front A / Front 1 measurement: M_{+1}(X) for Erdos Problem #891, k = 2.

    M_{+1}(X) = # {(a, b) : a, b >= 1, 2^a 3^b <= X, omega(2^a 3^b + 1) <= 2}

This is the "+1" companion of M(X) measured by explore_891_frontA.py (which
factors c - 1).  Corollary A1b (FRONT_A_891.md section 3, PROVEN) gives

    D(X) <= M_{+1}(X)      and      B_2(X) <= M_{+1}(X) + 5 M(X + 5),

so measuring M_{+1} completes the numerical evidence for Theorem A2, whose
hypothesis (S_{+1}) is exactly M_{+1}(X) = o((ln X)^2).

Heights: X = 10^6, 10^12, 10^15, 10^18 (matching the M-table of FRONT_A
section 5.2), plus an exhaustive X = 10^6 + 5 run that recomputes BOTH
M(10^6 + 5) and M_{+1}(10^6) so the full chain

    B_2(10^6) = 69  <=  D(10^6) + 5 M(10^6+5)   (Lemma A1, verified)
    B_2(10^6) = 69  <=  M_{+1}(10^6) + 5 M(10^6+5)   (Corollary A1b, NEW assert)
    D(10^6)   = 12  <=  M_{+1}(10^6)               (Corollary A1b diagonal part, NEW)

is checked with asserts in-script.  B_2(10^6) = 69 and D(10^6) = 12 are
certified constants from verify_frontA.py A2 / the k=2 certified sweep
(no bad start in (4372, 10^300]); they are re-derived here where cheap
(D is recomputed by direct window check; B_2 is taken as certified 69).

Model prediction (same convention as verify_frontA.py zscore): for random
m = 1 (mod 6), E[omega(m)] = ln ln X + MERTENS - 5/6 (the -5/6 removes the
p = 2, 3 terms; c + 1 = 1 mod 6 since 6 | c).  NOTE: sd convention
sd = sqrt(pred / n) matches verify_frontA.zscore; it treats omega as
approximately variance = pred per centre (Erdos-Kac variance is ln ln X,
which differs; the z is a consistency indicator, not a calibrated test).

Stdlib only.  Seeded Pollard-Brent (random.seed(891)), exact factorisation:
trial division to 10^5 + Pollard-Brent + 12-base Miller-Rabin (deterministic
below psi_12 = 318665857834031151167461; all values here are <= 10^18 + 1,
far below that threshold -- no probabilistic risk).

Usage:  python measure_Mplus1_891.py            # all four heights
        python measure_Mplus1_891.py 1e12 1e18  # subset
Output: stdout table + results_Mplus1_891.json
"""

from __future__ import annotations

import json
import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore_891_frontA import factorize, is_prime_power, omega  # noqa: E402

MERTENS = 0.2614972128476428  # same constant as verify_frontA.py
CERT_B2_1E6 = 69      # certified: verify_frontA.py A2 + k=2 sweep @ 10^300
CERT_D_1E6 = 12       # certified: the 12 diagonal centres, all <= 2304
CERT_M_1E6P5 = 87     # certified: FRONT_A 5.2 row 10^6 (recomputed below anyway)


def smooth_centres(X: int) -> list[int]:
    """All c = 2^a 3^b with a >= 1, b >= 1, c <= X (multiples of 6)."""
    centres: list[int] = []
    pw = 2
    while pw <= X:
        q = pw * 3
        while q <= X:
            centres.append(q)
            q *= 3
        pw *= 2
    return centres


def diagonal_centres(centres: list[int]) -> list[int]:
    """c such that [c, c+6) is entirely omega <= 2 (recomputed, not hardcoded)."""
    out = []
    for c in centres:
        if all(omega(x) <= 2 for x in range(c, c + 6)):
            out.append(c)
    return out


def measure_plus1(X: int, label: str) -> dict:
    """M_{+1}, N_{+1}, omega(c+1) histogram, mean, z at height X."""
    t0 = time.perf_counter()
    centres = smooth_centres(X)
    # structural sanity: every centre is a multiple of 6, so c + 1 = 1 (mod 6)
    assert all(c % 6 == 0 for c in centres)
    n = len(centres)
    m_plus1 = 0
    n_pp = 0
    hist: dict[int, int] = {}
    tot = 0
    for i, c in enumerate(centres):
        w = omega(c + 1)
        hist[w] = hist.get(w, 0) + 1
        tot += w
        if w <= 2:
            m_plus1 += 1
            if is_prime_power(c + 1):
                n_pp += 1
        if (i + 1) % 200 == 0:
            print(f"    {i + 1}/{n} centres [{time.perf_counter() - t0:.0f}s]", flush=True)
    mean = tot / n
    pred = math.log(math.log(X)) + MERTENS - 5.0 / 6.0
    sd = math.sqrt(pred / n)
    z = (mean - pred) / sd
    res = {
        "label": label,
        "X": X,
        "centres": n,
        "M_plus1": m_plus1,
        "frac_M_plus1": round(m_plus1 / n, 6),
        "N_plus1_primepower": n_pp,
        "omega_hist": dict(sorted(hist.items())),
        "mean_omega": round(mean, 5),
        "pred_mean": round(pred, 5),
        "z": round(z, 2),
        "seconds": round(time.perf_counter() - t0, 1),
    }
    print(f"X = {label}  ({X:,})")
    print(f"  centres (a,b >= 1, c <= X):   {n:,}")
    print(f"  M_+1(X) = # omega(c+1) <= 2:  {m_plus1:,}  = {m_plus1 / n:.6f} x centres")
    print(f"  N_+1(X) = # c+1 prime power:  {n_pp:,}")
    print(f"  omega(c+1) histogram:         {res['omega_hist']}")
    print(f"  mean omega(c+1) = {mean:.5f} vs prediction {pred:.5f}: z = {z:+.2f}")
    print(f"  [{res['seconds']}s]")
    return res


def main() -> None:
    random.seed(891)
    args = sys.argv[1:]
    if args:
        xs = [(float(a), int(float(a) * 10 ** 12)) for a in args]
        # allow plain integers too
        xs = [(a if "." not in str(a) else f"{a}", int(float(a) * 10 ** 12) if "." in str(a) else int(a))
              for a in args]
        results = [measure_plus1(X, str(a)) for a, X in xs]
    else:
        results = []
        for X, label in [(10**6, "1e6"), (10**12, "1e12"), (10**15, "1e15"), (10**18, "1e18")]:
            results.append(measure_plus1(X, label))

        # ---- exhaustive X = 10^6 + 5 chain (Corollary A1b, all asserts) ----
        X5 = 10**6 + 5
        centres5 = smooth_centres(X5)
        m_minus1 = sum(1 for c in centres5 if omega(c - 1) <= 2)
        print(f"\n=== exhaustive chain at X = 10^6 + 5 ===")
        print(f"  centres <= 10^6+5: {len(centres5)}  (FRONT_A 5.2 says 110)")
        assert len(centres5) == 110, f"expected 110 centres <= 1e6+5, got {len(centres5)}"
        print(f"  M(1e6+5) recomputed: {m_minus1}  (FRONT_A 5.2 says 87)")
        assert m_minus1 == CERT_M_1E6P5, f"M(1e6+5) {m_minus1} != certified {CERT_M_1E6P5}"
        # D(1e6): diagonal bad starts among centres <= 10^6 (recomputed)
        d1e6 = diagonal_centres(smooth_centres(10**6))
        print(f"  D(1e6) recomputed: {len(d1e6)}  centres: {d1e6}")
        assert len(d1e6) == CERT_D_1E6, f"D(1e6) {len(d1e6)} != certified {CERT_D_1E6}"
        assert sorted(d1e6) == [6, 12, 18, 24, 36, 48, 54, 72, 96, 144, 324, 2304], (
            "diagonal centre SET changed"
        )
        # M_{+1}(1e6) from the 1e6 run above (results[0])
        mp1 = results[0]["M_plus1"]
        print(f"  M_+1(1e6) = {mp1}")
        # Corollary A1b, diagonal part: D <= M_{+1}
        assert len(d1e6) <= mp1, f"A1b diagonal FAIL: D(1e6)={len(d1e6)} > M_+1(1e6)={mp1}"
        # Corollary A1b full: B_2 <= M_{+1}(X) + 5 M(X+5)
        rhs = mp1 + 5 * m_minus1
        print(f"  A1b chain: B_2(1e6) = {CERT_B2_1E6} <= M_+1(1e6) + 5 M(1e6+5) = {mp1} + 5*{m_minus1} = {rhs}")
        assert CERT_B2_1E6 <= rhs, f"A1b FAIL: B_2 {CERT_B2_1E6} > {rhs}"
        # also re-assert the Lemma A1 chain for completeness
        rhs_a1 = CERT_D_1E6 + 5 * m_minus1
        assert CERT_B2_1E6 <= rhs_a1, f"A1 FAIL: B_2 {CERT_B2_1E6} > {rhs_a1}"
        print(f"  Lemma A1 chain:   B_2(1e6) = {CERT_B2_1E6} <= D + 5M = {CERT_D_1E6} + 5*{m_minus1} = {rhs_a1}  OK")
        print("  *** ALL A1b/A1 ASSERTS PASS ***")

        # ---- comparison table M vs M_{+1} ----
        print("\n=== M vs M_{+1} (FRONT_A 5.2 rows) ===")
        cert_M = {"1e6": 87, "1e12": 242, "1e15": 325, "1e18": 418}
        for r in results:
            print(f"  {r['label']:>5}: M_+1 = {r['M_plus1']:,} ({r['frac_M_plus1']:.3f})  "
                  f"vs M = {cert_M[r['label']]:,}  |  N_+1 = {r['N_plus1_primepower']:,}  |  z = {r['z']:+.2f}")

    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_Mplus1_891.json")
    with open(out, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[results -> {out}]")
    print("*** FRONT 1 (M_{+1}) MEASUREMENT DONE ***")


if __name__ == "__main__":
    main()
