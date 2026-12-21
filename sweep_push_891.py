"""
Push of the certified smooth-centre sweep for Erdős Problem #891 beyond the
2026-12-20/21 limits.

Overlapping-range cross-checks (`selfcheck` mode) re-run the EXACT certified
configurations through THIS script's harness and assert the recorded numbers
(SUBMISSION_891.md, QWEN_NOTES_891.md, results_891.md):
    k=4 @ 10^24 : 4,575 bad starts, last 50,841, 133,426 centres
    k=5 @ 10^16 : 54,792 bad starts, last 207,900, 56,157 centres
    k=6 @ 10^12 : 893,250 bad starts, last 2,404,710, 11,598 centres
(k=2 @ 10^300 and k=3 @ 10^40 are NOT re-run here: their certified values are
already recorded and re-running them would cost hours without validating any
of the new ranges; the new ranges are k=5/6/7 only.)

Then `push` mode extends, with the SAME decision procedure (omega_gt_k and
check_centre are IMPORTED from verify_sweep_891.py, not copied):
    k=5 -> 10^18, 10^20, 10^22, 10^24
    k=6 -> 10^14, 10^16, 10^18, 10^20
    k=7 -> 10^10, 10^12, 10^14   (FIRST EXPLORATION, P_7 = 510510)

`audit7` mode validates the k=7 pipeline against a completely independent
method (omega sieve + interval arithmetic, no omega_gt_k, no smooth-centre
reduction) at N = 10^7 bad starts -- see k7 logic notes below.

Convention (inherited from verify_sweep_891.py, unchanged): a bad start n is
counted iff its window [n, n+P_k) lies in the swept region, i.e. n <= 10^exp10
and the window's unique P_k-multiple centre c = P_k * (17-smooth etc.) satisfies
c <= 10^exp10.  Every window of P_k consecutive integers contains exactly one
multiple of P_k, hence exactly one centre, so bad_count is the number of bad
starts (no double counting).

Usage:
    python sweep_push_891.py selfcheck        # re-certify 10^24/10^16/10^12
    python sweep_push_891.py audit7           # independent k=7 validation
    python sweep_push_891.py push             # full ladder (long!)
    python sweep_push_891.py pushk5 24        # single run: k=5 to 10^24
    python sweep_push_891.py pushk6 20        # single run: k=6 to 10^20
    python sweep_push_891.py pushk7 14        # single run: k=7 to 10^14
Stdlib only.
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_sweep_891 import (  # noqa: E402  (certified decision procedure)
    build_offset_order,
    check_centre,
    gen_smooth_multiples,
    omega_gt_k,
)

WORKERS = os.cpu_count() or 4

# Certified records to re-assert in selfcheck (k, exp10, bad_count, last_n, centres)
CERTIFIED = [
    (4, 24, 4_575, 50_841, 133_426),
    (5, 16, 54_792, 207_900, 56_157),
    (6, 12, 893_250, 2_404_710, 11_598),
]
K_PRIMES = {
    2: (2, 3),
    3: (2, 3, 5),
    4: (2, 3, 5, 7),
    5: (2, 3, 5, 7, 11),
    6: (2, 3, 5, 7, 11, 13),
    7: (2, 3, 5, 7, 11, 13, 17),
}

# Per-worker cache (filled by _init inside each worker process)
_G: dict = {}


def _init(k: int, primes: tuple[int, ...]) -> None:
    P = math.prod(primes)
    _G["k"] = k
    _G["P"] = P
    _G["primes"] = primes
    _G["order"] = build_offset_order(k, primes, P)


def _worker(chunk: list[int]):
    k = _G["k"]
    primes = _G["primes"]
    P = _G["P"]
    order = _G["order"]
    bads: list[tuple[int, int]] = []
    unres: list = []
    for c in chunk:
        b, u = check_centre(c, k, primes, P, order)
        for n in b:
            bads.append((n, c))
        if u and b:
            unres.append((c, b))
    return bads, unres


def sweep(k: int, exp10: int, workers: int = WORKERS, quiet: bool = False) -> dict:
    """Smooth-centre sweep exactly as verify_sweep_891.run_sweep, but with a
    per-worker initializer (the offset order is built once per process instead
    of being pickled with every chunk -- mandatory for k=7 where the order list
    has ~1.02M entries).  Decision procedure: verify_sweep_891.omega_gt_k."""
    limit = 10**exp10
    primes = K_PRIMES[k]
    P = math.prod(primes)
    t0 = time.perf_counter()
    centres = gen_smooth_multiples(primes, limit)
    t1 = time.perf_counter()
    if not quiet:
        print(
            f"=== k={k} (P_k={P}), limit=10^{exp10} | "
            f"{len(centres):,} smooth centres ({t1 - t0:.2f}s) ===",
            flush=True,
        )
    chunk_size = max(1, (len(centres) + workers * 12 - 1) // (workers * 12))
    chunks = [centres[i : i + chunk_size] for i in range(0, len(centres), chunk_size)]
    bads: list[tuple[int, int]] = []
    unres: list = []
    done = 0
    t_start = time.perf_counter()
    with ProcessPoolExecutor(
        max_workers=workers, initializer=_init, initargs=(k, primes)
    ) as ex:
        for chunk, (b, u) in zip(chunks, ex.map(_worker, chunks)):
            bads.extend(b)
            unres.extend(u)
            done += len(chunk)
            if not quiet and (done % (chunk_size * 4) == 0 or done == len(centres)):
                el = time.perf_counter() - t_start
                print(
                    f"    ... {done:,}/{len(centres):,} centres [{el:.0f}s, "
                    f"{done / max(el, 1e-9):,.0f} centres/s]",
                    flush=True,
                )
    assert not unres, f"UNRESOLVED centres encountered: {unres[:5]}"
    bads.sort()
    t2 = time.perf_counter()
    last_n = bads[-1][0] if bads else None
    last_c = bads[-1][1] if bads else None
    res = {
        "k": k,
        "P": P,
        "exp10": exp10,
        "limit": limit,
        "centres": len(centres),
        "bad_count": len(bads),
        "distinct_bad_centres": len({c for _, c in bads}),
        "last_n": last_n,
        "last_c": last_c,
        "unresolved": 0,
        "seconds": round(t2 - t0, 1),
    }
    if not quiet:
        print(
            f"--- k={k} @ 10^{exp10}: bad_starts={res['bad_count']:,} | "
            f"centres={res['centres']:,} | distinct_bad_centres={res['distinct_bad_centres']:,} | "
            f"last_n={last_n:,} (c={last_c:,}) | unresolved=0 | {res['seconds']:.0f}s",
            flush=True,
        )
    return res


# ---------- selfcheck: overlapping-range cross-check against certified records ----------

def selfcheck() -> None:
    t0 = time.perf_counter()
    results = []
    for k, exp10, bad_count, last_n, n_centres in CERTIFIED:
        r = sweep(k, exp10)
        results.append(r)
        assert r["bad_count"] == bad_count, (
            f"SELFCHECK FAILED k={k}@10^{exp10}: bad_count {r['bad_count']} != certified {bad_count}"
        )
        assert r["last_n"] == last_n, (
            f"SELFCHECK FAILED k={k}@10^{exp10}: last_n {r['last_n']} != certified {last_n}"
        )
        assert r["centres"] == n_centres, (
            f"SELFCHECK FAILED k={k}@10^{exp10}: centres {r['centres']} != certified {n_centres}"
        )
        print(f"SELFCHECK OK: k={k} @ 10^{exp10} == certified record ({bad_count:,}, {last_n:,})", flush=True)
    print(f"*** SELFCHECK PASSED: harness reproduces all 3 certified records ({time.perf_counter() - t0:.0f}s) ***", flush=True)
    _dump(results)


# ---------- audit7: independent validation of the k=7 pipeline ----------

def audit7() -> None:
    """Independent k=7 cross-check, deliberately avoiding omega_gt_k and the
    smooth-centre reduction entirely:
      1. sieve omega(m) for every m <= N + P_7 (standard sieve, independent
         code path from the sweep's per-number decision procedure);
      2. collect H = {x <= N+P_7 : omega(x) >= 8} (the k=7 "killers");
      3. bad starts n <= N are those whose window [n, n+P_7) avoids H;
      4. run the sweep at limit N+P_7 and compare the two bad-start SETS.
    At N = 10^7 the only x <= 10,510,510 with omega >= 8 is 9,699,690 =
    2*3*5*7*11*13*17*19 (the least number with 8 distinct prime factors), so
    the naive answer is N - P_7 = 9,489,490 bad starts -- a strong, fully
    predictable target for the sweep side.
    """
    N = 10**7
    P = 510_510
    X = N + P
    t0 = time.perf_counter()
    # 1. omega sieve (independent of verify_sweep_891 entirely)
    om = bytearray(X + 1)
    for p in range(2, X + 1):
        if om[p] == 0:  # p prime
            for mult in range(p, X + 1, p):
                om[mult] += 1
    t1 = time.perf_counter()
    H = [x for x in range(1, X + 1) if om[x] >= 8]
    assert H == [9_699_690], f"audit7: expected unique omega>=8 killer 9699690, got {H[:10]}"
    print(f"audit7: omega sieve done [{t1 - t0:.0f}s]; unique omega>=8 number <= {X:,}: {H}", flush=True)
    # 2. naive bad starts n <= N: window [n, n+P) avoids H
    naive_bad = [n for n in range(1, N + 1) if not (n <= H[0] <= n + P - 1)]
    assert len(naive_bad) == N - P, f"audit7 naive: expected {N - P:,}, got {len(naive_bad):,}"
    print(f"audit7: naive bad starts n <= 10^7: {len(naive_bad):,} (= 10^7 - 510510)", flush=True)
    # 3. sweep side at limit X (centres <= X cover every window with n <= N);
    #    X is not a power of 10, hence sweep_limit with an explicit limit.
    res = sweep_limit(7, X, workers=WORKERS)
    sweep_bad_ns = sorted(n for n, c in res["bads"] if n <= N)
    assert sweep_bad_ns == naive_bad, (
        f"audit7 MISMATCH: sweep vs naive differ; sweep-only={sorted(set(sweep_bad_ns) - set(naive_bad))[:10]}, "
        f"naive-only={sorted(set(naive_bad) - set(sweep_bad_ns))[:10]}"
    )
    print(
        f"audit7 OK: sweep (limit {X:,}) == naive sieve, exactly {len(naive_bad):,} bad starts, "
        f"set-identical | sweep total bads (incl. n > N): {res['bad_count']:,} | "
        f"centres={res['centres']:,} | [{time.perf_counter() - t0:.0f}s]",
        flush=True,
    )


def sweep_limit(k: int, limit: int, workers: int = WORKERS) -> dict:
    """Same as sweep() but with an arbitrary (non-power-of-10) limit; returns
    the full bads list for set comparisons."""
    primes = K_PRIMES[k]
    P = math.prod(primes)
    t0 = time.perf_counter()
    centres = gen_smooth_multiples(primes, limit)
    chunk_size = max(1, (len(centres) + workers * 12 - 1) // (workers * 12))
    chunks = [centres[i : i + chunk_size] for i in range(0, len(centres), chunk_size)]
    bads: list[tuple[int, int]] = []
    unres: list = []
    with ProcessPoolExecutor(
        max_workers=workers, initializer=_init, initargs=(k, primes)
    ) as ex:
        for b, u in ex.map(_worker, chunks):
            bads.extend(b)
            unres.extend(u)
    assert not unres, f"audit7: UNRESOLVED: {unres[:5]}"
    bads.sort()
    return {
        "centres": len(centres),
        "bad_count": len(bads),
        "bads": bads,
        "seconds": round(time.perf_counter() - t0, 1),
    }


# ---------- smoke7: wired k=7 pipeline check with a hand-provable answer ----------

def smoke7() -> None:
    """Limit 600,000 -> exactly one centre (510,510).  Every x <= 1,021,019
    has omega(x) <= 7 (the least integer with 8 distinct prime factors is
    2*3*5*7*11*13*17*19 = 9,699,690 > 1,021,019), so EVERY window
    [n, n+510510) inside [1, 1021019] is bad: expected bad_count = 510,510,
    last_n = 510,510, centres = 1.  This exercises the k=7 offset order
    (~1.02M entries), check_centre window logic and omega_gt_k end-to-end."""
    t0 = time.perf_counter()
    res = sweep_limit(7, 600_000, workers=WORKERS)
    assert res["centres"] == 1, f"smoke7: expected 1 centre, got {res['centres']}"
    assert res["bad_count"] == 510_510, f"smoke7: expected 510510 bad starts, got {res['bad_count']}"
    assert res["bads"][-1][0] == 510_510, f"smoke7: expected last_n 510510, got {res['bads'][-1][0]}"
    assert len({n for n, _ in res["bads"]}) == 510_510, "smoke7: duplicate starts (centre logic)"
    print(f"smoke7 OK: k=7 @ 6*10^5 -> {res['bad_count']:,} bad starts, last_n=510,510 "
          f"[{time.perf_counter() - t0:.0f}s]", flush=True)


# ---------- push ladder ----------

def push_one(k: int, exp10: int) -> dict:
    r = sweep(k, exp10)
    # Monotonicity guard: pushing the limit must never DECREASE the bad count.
    return r


def push() -> None:
    ladder = [
        (7, 10), (6, 14), (5, 18),   # calibration rung
        (6, 16), (5, 20),            #
        (7, 12), (5, 22),            #
        (6, 18), (7, 14),            #
        (5, 24), (6, 20),            # top rung
    ]
    results = []
    prev: dict[int, dict] = {}
    t0 = time.perf_counter()
    for k, exp10 in ladder:
        r = push_one(k, exp10)
        results.append(r)
        if k in prev:
            assert r["bad_count"] >= prev[k]["bad_count"], (
                f"PUSH MONOTONICITY FAILED: k={k} 10^{exp10} bad_count {r['bad_count']} "
                f"< previous 10^{prev[k]['exp10']}: {prev[k]['bad_count']}"
            )
        prev[k] = r
        _dump(results)
    print(f"*** PUSH LADDER COMPLETE ({time.perf_counter() - t0:.0f}s total) ***", flush=True)
    _dump(results)


def _dump(results: list[dict]) -> None:
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_sweep_push.json")
    with open(out, "w") as f:
        json.dump(results, f, indent=2)
    print(f"    [results -> {out}]", flush=True)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "selfcheck"
    print(f"sweep_push_891 | mode={mode} | workers={WORKERS}", flush=True)
    if mode == "selfcheck":
        selfcheck()
    elif mode == "audit7":
        audit7()
    elif mode == "smoke7":
        smoke7()
    elif mode == "push":
        push()
    elif mode == "pushk5":
        _dump([push_one(5, int(sys.argv[2]))])
    elif mode == "pushk6":
        _dump([push_one(6, int(sys.argv[2]))])
    elif mode == "pushk7":
        _dump([push_one(7, int(sys.argv[2]))])
    else:
        raise SystemExit(f"unknown mode {mode!r}; expected selfcheck|audit7|push|pushk5|pushk6|pushk7")
