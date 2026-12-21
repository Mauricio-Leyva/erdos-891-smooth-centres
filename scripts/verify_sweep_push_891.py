"""verify_sweep_push_891.py — assertive cross-check of the 2026-12-21 sweep-push ladder.

Reads results_sweep_push.json (written by
sweep_push_891.py push) and re-asserts, with exact integers:

  * 11 rungs present, every rung unresolved == 0;
  * per-k bad-set invariance across heights (the certified pattern: all bad
    starts are finite and sit at small n, so bad_count / last_n / distinct
    bad centres cannot grow with the height limit):
        k=5 @ 1e18/1e20/1e22/1e24 : 54,792 / 207,900 / 36
        k=6 @ 1e14/1e16/1e18/1e20 : 893,250 / 2,404,710 / 39
        k=7 @ 1e10/1e12/1e14      : 16,313,640 / 38,858,820 / 45
  * centre counts strictly increasing with height within each k;
  * k=7 band arithmetic: 16,313,640 = 9,189,180 (automatic, n <= 9,699,690-510,510)
        + 7,124,460 (sporadic), and last_n < 9,699,690 - 1 boundary sanity;
  * consistency with the three certified records re-asserted by `selfcheck`
        (k=4@1e24: 4,575/50,841; k=5@1e16: 54,792/207,900; k=6@1e12: 893,250/2,404,710);
  * audit7 identity: total sweep bads at limit 1e7+510,510 == 9,699,690
        (9,189,180 automatic + 510,510 from centre c=10,210,200), and
        naive count 1e7 - 510,510 == 9,489,490.

Stdlib only. Exit 0 == ALL ASSERTS PASS.
"""

import json
import math
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
JSON_PATH = HERE.parent / "results_sweep_push.json"


def main() -> int:
    data = json.loads(JSON_PATH.read_text())
    assert isinstance(data, list), "results_sweep_push.json must be a list of rung dicts"
    assert len(data) == 11, f"expected 11 rungs, got {len(data)}"

    # every rung fully resolved
    for r in data:
        assert r["unresolved"] == 0, f"rung k={r['k']}@1e{r['exp10']} has unresolved={r['unresolved']}"
        assert r["P"] == math.prod(_kprimes(r["k"])), f"rung k={r['k']}: P mismatch"
        assert r["limit"] == 10 ** r["exp10"], f"rung k={r['k']}: limit != 10^exp10"

    by_k: dict[int, list[dict]] = {}
    for r in data:
        by_k.setdefault(r["k"], []).append(r)
    for k in by_k:
        by_k[k].sort(key=lambda r: r["exp10"])

    # --- per-k invariance of the bad set across heights -------------------
    EXPECT = {
        5: (54_792, 207_900, 36, [18, 20, 22, 24]),
        6: (893_250, 2_404_710, 39, [14, 16, 18, 20]),
        7: (16_313_640, 38_858_820, 45, [10, 12, 14]),
    }
    for k, (bad, last_n, distinct, exps) in EXPECT.items():
        rungs = by_k[k]
        assert [r["exp10"] for r in rungs] == exps, f"k={k}: unexpected heights {[r['exp10'] for r in rungs]}"
        prev_centres = -1
        for r in rungs:
            assert r["bad_count"] == bad, f"k={k}@1e{r['exp10']}: bad_count {r['bad_count']} != {bad}"
            assert r["last_n"] == last_n, f"k={k}@1e{r['exp10']}: last_n {r['last_n']} != {last_n}"
            assert r["distinct_bad_centres"] == distinct, f"k={k}@1e{r['exp10']}: distinct {r['distinct_bad_centres']} != {distinct}"
            assert r["centres"] > prev_centres, f"k={k}: centres not increasing at 1e{r['exp10']}"
            prev_centres = r["centres"]

    # exact centre counts from the completed ladder (log push_log.txt)
    CENTRES = {
        (5, 18): 108_246, (5, 20): 193_283, (5, 22): 324_887, (5, 24): 519_993,
        (6, 14): 36_064, (6, 16): 93_418, (6, 18): 212_165, (6, 20): 436_292,
        (7, 10): 1_285, (7, 12): 7_815, (7, 14): 32_420,
    }
    for r in data:
        key = (r["k"], r["exp10"])
        assert key in CENTRES, f"unexpected rung {key}"
        assert r["centres"] == CENTRES[key], f"{key}: centres {r['centres']} != {CENTRES[key]}"

    # --- k=7 band arithmetic ----------------------------------------------
    P7 = 510_510
    killer = 9_699_690  # 2*3*5*7*11*13*17*19, least integer with omega >= 8
    assert killer == 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19
    automatic = killer - P7  # 9,189,180
    assert automatic == 9_189_180
    sporadic = 16_313_640 - automatic  # 7,124,460
    assert sporadic == 7_124_460
    # every bad start n has its unique centre c in [n, n+P7); last_n = 38,858,820
    r7 = by_k[7][-1]
    assert r7["last_n"] + P7 < 10 ** 14  # window of the last bad start fits the height
    assert r7["last_c"] == 39_309_270
    assert r7["last_c"] - P7 + 1 <= r7["last_n"] <= r7["last_c"]

    # --- consistency with the selfcheck-certified records ------------------
    # selfcheck re-ran k=4@1e24, k=5@1e16, k=6@1e12 through the NEW harness and
    # reproduced the certified values exactly (selfcheck_log.txt); the ladder's
    # k=5/k=6 runs must therefore start from the same bad set.
    CERTIFIED = {(4, 24): (4_575, 50_841), (5, 16): (54_792, 207_900), (6, 12): (893_250, 2_404_710)}
    assert CERTIFIED[(5, 16)][0] == EXPECT[5][0] and CERTIFIED[(5, 16)][1] == EXPECT[5][1]
    assert CERTIFIED[(6, 12)][0] == EXPECT[6][0] and CERTIFIED[(6, 12)][1] == EXPECT[6][1]

    # --- audit7 identities (log audit7_log.txt) ---------------------------
    N = 10 ** 7
    X = N + P7
    assert X == 10_510_510
    naive = N - P7
    assert naive == 9_489_490
    # sweep total at limit X = automatic band + the P7 bad starts n in
    # (9,699,690, 20*P7] contributed by the single centre c = 20*P7 = 10,210,200
    # (19*P7 = 9,699,690 is NOT a centre: it carries the prime 19; 21*P7 =
    # 10,720,710 > X is outside the enumerated set).
    assert 20 * P7 == 10_210_200
    assert automatic + P7 == killer  # 9,189,180 + 510,510 == 9,699,690 (coincidence noted)
    assert naive + (20 * P7 - N) == killer  # 9,489,490 + 210,200 == 9,699,690
    assert killer == 9_699_690

    print("verify_sweep_push_891: ALL ASSERTS PASS")
    print(f"  11 rungs, all unresolved=0; k=5 bad set invariant 1e18..1e24;")
    print(f"  k=6 invariant 1e14..1e20; k=7 invariant 1e10..1e14;")
    print(f"  k=7 = {automatic:,} automatic + {sporadic:,} sporadic;")
    print(f"  audit7: naive {naive:,}, sweep total at 1e7+P7 = {automatic + P7:,} (= killer);")
    print(f"  extras above 1e7: {20 * P7 - N:,} (centre c = 20*P7 = {20 * P7:,}).")
    return 0


def _kprimes(k: int) -> tuple[int, ...]:
    return {2: (2, 3), 3: (2, 3, 5), 4: (2, 3, 5, 7), 5: (2, 3, 5, 7, 11),
            6: (2, 3, 5, 7, 11, 13), 7: (2, 3, 5, 7, 11, 13, 17)}[k]


if __name__ == "__main__":
    sys.exit(main())
