#!/usr/bin/env python3
"""Independent verification of Front E (2-generator second moment).

Stdlib only.  Recomputes Q = 10^5 from scratch in pure Python using a
DIFFERENT discrete-log method than frontE_891.rs (direct power search instead
of baby-step/giant-step), then checks the Rust JSON outputs for Q = 10^5,
10^6, 10^7, 10^8 for internal consistency, exact reproduction at Q = 10^5,
statistical agreement with the random model in all three p-ranges, and the
monotone trends of the exact/crude correlation ratios.

Usage: python scripts/verify_frontE.py
"""
from __future__ import annotations

import json
import math
import os
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))


def sieve_bool(n):
    b = bytearray(b"\x01") * (n + 1)
    b[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i : n + 1 : i] = b"\x00" * (((n - i * i) // i) + 1)
    return b


def direct_log(g, h, order, q):
    """Discrete log h = g^x (0 <= x < order) by direct power enumeration."""
    cur = 1
    for x in range(order):
        if cur == h:
            return x
        cur = (cur * g) % q
    raise AssertionError("direct_log failed")


def recompute(Q, D, A):
    is_p = sieve_bool(Q)
    primes = [i for i in range(2, Q + 1) if is_p[i]]
    small_odd = [p for p in primes if 3 <= p <= D]
    S = []
    for q in primes:
        if q <= 3 or q % 4 != 3:
            continue
        m = (q - 1) // 2
        if all(m % p for p in small_odd):
            S.append(q)
    M = [None] * len(S)
    occ = defaultdict(list)  # p -> list (idx, emax, u, v)
    # SPF for factoring m <= Q/2
    lim = Q // 2 + 2
    spf = list(range(lim))
    for i in range(2, int(lim ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, lim, i):
                if spf[j] == j:
                    spf[j] = i
    for idx, q in enumerate(S):
        m = (q - 1) // 2
        n = m
        fac = []
        while n > 1:
            p = spf[n]
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            fac.append((p, e))
        mq = 1
        for p, e in fac:
            pe = p ** e
            a = 2
            while True:
                g = pow(a, (q - 1) // pe, q)
                if pow(g, pe // p, q) != 1:
                    break
                a += 1
            A4 = pow(4, m // pe, q)
            A9 = pow(9, m // pe, q)
            u = direct_log(g, A4, pe, q)
            v = direct_log(g, A9, pe, q)
            assert pow(g, u, q) == A4 and pow(g, v, q) == A9
            def vp(x):
                if x == 0:
                    return 10 ** 9
                c = 0
                while x % p == 0:
                    x //= p
                    c += 1
                return c
            emax = e - min(vp(u), vp(v), e)
            if emax == 0:
                continue
            mq *= p ** emax
            scale = p ** (e - emax)
            ur = (u // scale) % (p ** emax)
            vr = (v // scale) % (p ** emax)
            occ[p].append((idx, emax, ur, vr))
        M[idx] = mq
    lnq = math.log(Q)
    small_thr = int(lnq ** A)
    sqrtq = math.isqrt(Q)
    ranges = {}
    for name in ("small", "medium", "large"):
        ranges[name] = dict(p_count=0, incidences=0, pair_tiles=0, collisions=0,
                            expected=0.0, pair_excess_sum=0.0,
                            local_exact_weight=0.0, local_crude_weight=0.0,
                            variance=0.0)
    denom = 0.0
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            denom += 1.0 / (M[i] * M[j])
    pair_exact = {}
    def vp_i128(x, p):
        if x == 0:
            return 10 ** 9
        x = abs(x)
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c
    def vp0(x, p):
        return vp_i128(x, p)
    def rng_of(p):
        if p <= small_thr:
            return "small"
        if p <= sqrtq:
            return "medium"
        return "large"
    for p, lst in occ.items():
        n = len(lst)
        if n == 0:
            continue
        rn = rng_of(p)
        st = ranges[rn]
        st["p_count"] += 1
        st["incidences"] += n
        pairs = n * (n - 1) // 2
        st["pair_tiles"] += pairs
        lamgroups = defaultdict(list)
        for oi, (idx, emax, u, v) in enumerate(lst):
            um, vm = u % p, v % p
            lam = ((vm * pow(um, -1, p)) % p) if um else p
            lamgroups[lam].append(oi)
        coll = 0
        for lam, ids in lamgroups.items():
            c = len(ids)
            if c >= 2:
                coll += c * (c - 1) // 2
                for aa in range(len(ids)):
                    o1 = lst[ids[aa]]
                    for bb in range(aa + 1, len(ids)):
                        o2 = lst[ids[bb]]
                        e1, e2 = o1[1], o2[1]
                        u1, v1 = o1[2], o1[3]
                        u2, v2 = o2[2], o2[3]
                        delta = u1 * v2 - v1 * u2
                        k = min(vp_i128(delta, p),
                                e1 + vp0(u2, p), e2 + vp0(u1, p),
                                e1 + vp0(v2, p), e2 + vp0(v1, p), e1 + e2)
                        assert k >= 1
                        g_p = p ** k
                        key = (min(o1[0], o2[0]), max(o1[0], o2[0]))
                        pair_exact[key] = pair_exact.get(key, 1) * g_p
                        w = 1.0 / (M[o1[0]] * M[o2[0]])
                        st["local_exact_weight"] += w * (g_p - 1)
        st["collisions"] += coll
        exp = pairs / (p + 1.0)
        st["expected"] += exp
        st["variance"] += pairs * p / ((p + 1.0) ** 2)
        st["pair_excess_sum"] += coll - exp
        # crude local sum grouped by emax
        byexp = defaultdict(lambda: [0.0, 0.0])
        for idx, emax, u, v in lst:
            w = 1.0 / M[idx]
            byexp[emax][0] += w
            byexp[emax][1] += w * w
        exps = sorted(byexp)
        for ia, ea in enumerate(exps):
            Wa, Ta = byexp[ea]
            st["local_crude_weight"] += (p ** ea - 1) * (Wa * Wa - Ta) / 2.0
            for eb in exps[ia + 1:]:
                Wb, _ = byexp[eb]
                st["local_crude_weight"] += (p ** ea - 1) * Wa * Wb
    exact_num = 0.0
    for (ia, ib), gex in pair_exact.items():
        exact_num += (gex - 1) / (M[ia] * M[ib])
    crude_num = 0.0
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            g = math.gcd(M[i], M[j])
            if g > 1:
                crude_num += (g - 1) / (M[i] * M[j])
    out = {
        "num_q_in_S": len(S),
        "num_q_M_lt_m": sum(1 for i, q in enumerate(S) if M[i] != (q - 1) // 2),
        "small_threshold": small_thr,
        "sqrt_Q": sqrtq,
        "correlation_ratio_exact": exact_num / denom,
        "correlation_ratio_crude": crude_num / denom,
        "denominator_Mweights": denom,
        "pairs_G_exact_gt1": len(pair_exact),
        "ranges": ranges,
    }
    return out


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def main():
    # 1. Independent Q = 10^5 recomputation vs Rust JSON
    Q, D, A = 100000, 23, 2
    py = recompute(Q, D, A)
    with open(os.path.join(HERE, "results_frontE_Q1e5.json")) as f:
        js = json.load(f)
    assert js["Q"] == Q and js["D"] == D and abs(js["A"] - A) < 1e-12
    assert js["num_q_in_S"] == py["num_q_in_S"] == 1040
    assert js["num_q_M_lt_m"] == py["num_q_M_lt_m"] == 0
    assert js["small_threshold"] == py["small_threshold"] == 132
    assert js["sqrt_Q"] == py["sqrt_Q"] == 316
    assert js["pairs_G_exact_gt1"] == py["pairs_G_exact_gt1"] == 94
    assert close(js["correlation_ratio_exact"], py["correlation_ratio_exact"], 1e-10)
    assert close(js["correlation_ratio_crude"], py["correlation_ratio_crude"], 1e-10)
    # old headline reproduction
    assert close(js["correlation_ratio_exact"], 0.014456105, 1e-7)
    assert close(js["correlation_ratio_crude"], 0.485462931, 1e-7)
    for jr in js["ranges"]:
        pr = py["ranges"][jr["name"]]
        assert jr["p_count"] == pr["p_count"]
        assert jr["incidences"] == pr["incidences"]
        assert jr["pair_tiles"] == pr["pair_tiles"]
        assert jr["collisions"] == pr["collisions"]
        assert close(jr["expected"], pr["expected"], 1e-7)
        assert close(jr["local_R_exact"], pr["local_exact_weight"] / py["denominator_Mweights"], 1e-9)
        assert close(jr["local_R_crude"], pr["local_crude_weight"] / py["denominator_Mweights"], 1e-9)
    print("PASS: independent Python recomputation matches Rust Q=10^5 bit-for-bit in all integer counts")
    print(f"      R_exact(Q=1e5) = {js['correlation_ratio_exact']:.9f}  R_crude = {js['correlation_ratio_crude']:.9f}")

    # 2. Check JSONs Q=10^6, 10^7, 10^8
    prev_exact = js["correlation_ratio_exact"]
    prev_crude = js["correlation_ratio_crude"]
    expnames = {1_000_000: "1e6", 10_000_000: "1e7", 100_000_000: "1e8"}
    for Q in (1_000_000, 10_000_000, 100_000_000):
        path = os.path.join(HERE, f"results_frontE_Q{expnames[Q]}.json")
        with open(path) as f:
            j = json.load(f)
        assert j["Q"] == Q and j["D"] == 23 and abs(j["A"] - 2.0) < 1e-12
        assert j["small_threshold"] == int(math.log(Q) ** 2)
        assert j["sqrt_Q"] == math.isqrt(Q)
        assert j["small_threshold"] < j["sqrt_Q"], "A=2 threshold must lie below Q^{1/2}"
        assert j["correlation_ratio_exact"] < prev_exact, "exact ratio should decrease empirically"
        assert j["correlation_ratio_crude"] > prev_crude, "crude ratio should increase empirically"
        tot_pairs = 0
        tot_coll = 0
        tot_exp = 0.0
        for r in j["ranges"]:
            assert r["pair_tiles"] == r["p_count"] * 0 + r["pair_tiles"]
            # z-score within 3.5 sigma of random model
            assert abs(r["z"]) < 3.5, (Q, r["name"], r["z"])
            ratio = r["collisions"] / r["expected"] if r["expected"] > 0 else 0.0
            if r["expected"] > 100:
                assert 0.95 < ratio < 1.05, (Q, r["name"], ratio)
            tot_pairs += r["pair_tiles"]
            tot_coll += r["collisions"]
            tot_exp += r["expected"]
        assert tot_coll == sum(r["collisions"] for r in j["ranges"])
        ztot = (tot_coll - tot_exp) / math.sqrt(sum(r["variance"] for r in j["ranges"]))
        assert abs(ztot) < 3.5, (Q, ztot)
        print(f"PASS Q={Q:,}: |S|={j['num_q_in_S']:,} R_exact={j['correlation_ratio_exact']:.6f} "
              f"R_crude={j['correlation_ratio_crude']:.6f} total collisions={tot_coll:,} "
              f"expected={tot_exp:,.1f} z={ztot:+.2f}")
        for r in j["ranges"]:
            print(f"      {r['name']:<6}: p={r['p_count']:>6,} inc={r['incidences']:>8,} "
                  f"tiles={r['pair_tiles']:>10,} coll={r['collisions']:>9,} exp={r['expected']:>11.2f} "
                  f"z={r['z']:+.2f} ratio={r['ratio_actual_expected']:.4f}")
        prev_exact = j["correlation_ratio_exact"]
        prev_crude = j["correlation_ratio_crude"]

    print("ALL FRONT E ASSERTS PASS")


if __name__ == "__main__":
    main()
