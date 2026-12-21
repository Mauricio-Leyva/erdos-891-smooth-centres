#!/usr/bin/env python3
"""Tiny arithmetic check for FRONT_F_891.md (theory-only support; no sweeps)."""
import math

def v_p(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

# h_5, h_7, h_11 for H_p = <2,3>
def order_mod(a, p):
    o, x = 1, a % p
    while x != 1:
        x = x * a % p
        o += 1
    return o

h = {p: math.lcm(order_mod(2, p), order_mod(3, p)) for p in (5, 7, 11)}
assert h == {5: 4, 7: 6, 11: 10}, h

for P in (10**6, 10**9, 10**12, 10**18):
    L2 = math.log(math.log(P))          # ln ln P
    lnP = math.log(P)
    R = P / L2
    assert R * R > P
    # log M_{R,P} <= pi(R) log P <= 2 R log P / log R for R >= 10
    logM_bound = 2.0 * R * lnP / math.log(R)
    assert logM_bound < 0.9 * P, (P, logM_bound / P)
    # residual bound ratio P^2/(R^2 log R) vs (ln ln P)^2: exactly ~1/log P
    resid = P * P / (R * R * math.log(R))
    assert resid < 0.15 * L2 * L2, (P, resid, L2 * L2)
    # class (1,0): pi(P)/R <= (P/(lnP-1))/R < 1 for large P
    assert (P / (lnP - 1.0)) / R < 0.5
    # fixed small primes 5,7,11 have full h_p inside M_{R,P}
    for p in (5, 7, 11):
        for r, e in ((2, v_p(h[p], 2)), (3, v_p(h[p], 3)), (5, v_p(h[p], 5))):
            if e:
                # floor(log_r P) >= e
                assert r ** e <= P
print("ALL FRONT F BOUND ASSERTS PASS")
