#!/usr/bin/env python3
"""Cross-check the independent Rust sweep engine outputs.

Stdlib only.  Verifies:
  * selftest log passed;
  * the three re-verified certified records match EXACTLY:
      k=5 @ 10^24: 54,792 bad starts / last_n 207,900 / 519,993 centres
      k=6 @ 10^20: 893,250 / 2,404,710 / 436,292 centres
      k=7 @ 10^14: 16,313,640 / 38,858,820 / 32,420 centres
  * new pushes k=6@1e24, k=7@1e16/1e18/1e24 are deterministic below psi_13
    and have the same bad-start ranges as the re-verified records;
  * every JSON's ranges reconstruct bad_count, distinct_bad_centres, last_n,
    last_c; ranges are disjoint; every centre c is P_k-smooth and c<=limit;
    centre counts are independently regenerated in Python;
  * results agree with the earlier Python sweep JSON results_sweep_push.json.
"""
from __future__ import annotations

import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PSI13 = 3_317_044_064_679_887_385_961_981


def bases(k):
    ps = [2, 3, 5, 7, 11, 13, 17]
    return tuple(ps[:k])


def smooth_count(primes, limit):
    P = math.prod(primes)
    if P > limit:
        return 0
    out = [P]
    for p in primes:
        new_items = []
        for x in out:
            v = x * p
            while v <= limit:
                new_items.append(v)
                v *= p
        out.extend(new_items)
    return len(out)


def check_json(path):
    with open(path) as f:
        d = json.load(f)
    k = d["k"]
    P = d["P"]
    primes = bases(k)
    assert P == math.prod(primes)
    limit = int(d["limit"])
    assert limit == 10 ** d["exp10"]
    assert d["unresolved"] == 0
    assert d["deterministic"] is True
    assert int(d["psi13"]) == PSI13
    max_bound = int(d["max_tested_bound"])
    assert max_bound == limit + P - 1
    assert max_bound < PSI13, "not deterministic below psi_13!"
    ranges = d["ranges"]
    prev_hi = None
    total = 0
    last_n = -1
    last_c = None
    seen_c = set()
    for r in ranges:
        c = int(r["c"])
        lo = int(r["n_lo"])
        hi = int(r["n_hi"])
        cnt = int(r["count"])
        assert c <= limit
        assert c % P == 0
        # c must be P_k-smooth (strip base primes -> 1)
        x = c
        for p in primes:
            while x % p == 0:
                x //= p
        assert x == 1, f"centre {c} not {k}-smooth"
        assert lo <= hi
        assert cnt == hi - lo + 1
        assert 1 <= lo and hi <= c
        assert lo >= c - P + 1
        assert c not in seen_c
        seen_c.add(c)
        if prev_hi is not None:
            assert lo > prev_hi, "ranges not disjoint/increasing"
        prev_hi = hi
        total += cnt
        if hi > last_n:
            last_n = hi
            last_c = c
    assert total == d["bad_count"]
    assert len(ranges) == d["distinct_bad_centres"]
    assert last_n == int(d["last_n"])
    assert last_c == int(d["last_c"])
    assert total > 0
    # note: d['centres'] is checked separately (regenerated in main)
    return d


def main():
    # selftest log
    with open(os.path.join(HERE, "rust_sweep_selftest_log.txt")) as f:
        st = f.read()
    assert "ALL SELFTESTS PASS" in st
    print("PASS: selftest log ends with ALL SELFTESTS PASS")

    files = {
        "k5_1e24": "results_rust_k5_1e24.json",
        "k6_1e20": "results_rust_k6_1e20.json",
        "k7_1e14": "results_rust_k7_1e14.json",
        "k6_1e24": "results_rust_k6_1e24.json",
        "k7_1e16": "results_rust_k7_1e16.json",
        "k7_1e18": "results_rust_k7_1e18.json",
        "k7_1e24": "results_rust_k7_1e24.json",
    }
    data = {}
    for key, name in files.items():
        path = os.path.join(HERE, name)
        assert os.path.exists(path), f"missing {path}"
        data[key] = check_json(path)
        print(f"PASS internal ranges/smoothness/determinism: {name}")

    # Exact certified records
    expected = {
        "k5_1e24": (5, 24, 519_993, 54_792, 36, 207_900, 207_900),
        "k6_1e20": (6, 20, 436_292, 893_250, 39, 2_404_710, 2_432_430),
        "k7_1e14": (7, 14, 32_420, 16_313_640, 45, 38_858_820, 39_309_270),
    }
    for key, (k, e, centres, bad, dc, ln, lc) in expected.items():
        d = data[key]
        assert (d["k"], d["exp10"], d["centres"], d["bad_count"],
                d["distinct_bad_centres"], int(d["last_n"]), int(d["last_c"])) == (
            k, e, centres, bad, dc, ln, lc
        ), key
        print(f"PASS certified record reproduced exactly: k={k} @ 10^{e} "
              f"({bad:,} bad, last_n={ln:,}, centres={centres:,})")

    # Push invariants: bad-start ranges identical to the certified records
    pushes = {
        "k6_1e24": ("k6_1e20", 6, 24, 1_483_419, 893_250, 2_404_710),
        "k7_1e16": ("k7_1e14", 7, 16, 105_217, 16_313_640, 38_858_820),
        "k7_1e18": ("k7_1e14", 7, 18, 287_457, 16_313_640, 38_858_820),
        "k7_1e24": ("k7_1e14", 7, 24, 3_032_936, 16_313_640, 38_858_820),
    }
    for key, (ref, k, e, centres, bad, ln) in pushes.items():
        d = data[key]
        r = data[ref]
        assert (d["k"], d["exp10"], d["centres"], d["bad_count"], int(d["last_n"])) == (
            k, e, centres, bad, ln
        ), key
        assert d["ranges"] == r["ranges"], f"{key} ranges differ from {ref}"
        print(f"PASS push k={k} @ 10^{e}: {bad:,} bad starts, last_n={ln:,}, "
              f"{centres:,} centres, ranges == record")

    # Independent Python regeneration of smooth-centre counts
    for key in ("k5_1e24", "k6_1e20", "k7_1e14", "k6_1e24", "k7_1e16", "k7_1e18", "k7_1e24"):
        d = data[key]
        c = smooth_count(bases(d["k"]), int(d["limit"]))
        assert c == d["centres"], (key, c, d["centres"])
        print(f"PASS independent Python centre count: {key} = {c:,}")

    # Cross-check against the earlier Python ladder JSON (counts / last_n only)
    with open(os.path.join(ROOT, "results_sweep_push.json")) as f:
        ladder = json.load(f)
    lut = {(x["k"], x["exp10"]): x for x in ladder}
    for key, (k, e) in {"k5_1e24": (5, 24), "k6_1e20": (6, 20), "k7_1e14": (7, 14)}.items():
        old = lut[(k, e)]
        new = data[key]
        assert old["bad_count"] == new["bad_count"]
        assert old["last_n"] == int(new["last_n"])
        assert old["centres"] == new["centres"]
        assert old["distinct_bad_centres"] == new["distinct_bad_centres"]
    print("PASS cross-check vs earlier Python ladder JSON (counts, last_n, centres)")
    print("ALL RUST SWEEP CROSS-CHECKS PASS")


if __name__ == "__main__":
    main()
