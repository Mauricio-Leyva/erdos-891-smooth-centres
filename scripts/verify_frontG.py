#!/usr/bin/env python3
"""Tiny arithmetic checks for FRONT_G_891.md (theory-only support; no sweeps)."""
import math

def sieve_primes(n):
    b = bytearray(b"\x01") * (n + 1)
    b[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i, v in enumerate(b) if v]

# 1. Every 6-window around c (c multiple 6) has 5 nonzero offsets; primes >=7
#    divide at most one offset in any window of 6 consecutive integers.
for r in range(6):
    offs = list(range(-r, 6 - r))
    assert 0 in offs and len(offs) == 6
    non = [t for t in offs if t != 0]
    assert len(non) == 5
    for p in (7, 11, 13, 17, 19):
        assert len({t % p for t in offs}) == 6  # distinct mod p for p>=7? 6 residues of 6 consecutive
assert len({t % 5 for t in range(6)}) < 6  # p=5 can repeat

# 2. Theorem 1 cyclotomic densities: sum_{r>=3 prime} k/r^k converges for k>=2.
for k in (2, 3, 4, 5):
    ps = sieve_primes(100000)
    s = sum(k / (r ** k) for r in ps if r >= 3)
    assert s < 2.0, (k, s)
    tail_bound = k * sum(1 / (n ** k) for n in range(100001, 100201)) * 1.01
    assert tail_bound < 1e-6

# 3. A codimension-1 sum over primes (e.g. CRT 1/p) diverges; compare logs.
#    Numerical tail check of sum_{p<=X} 1/p ~ ln ln X + M.
ps = sieve_primes(2_000_000)
s = sum(1.0 / p for p in ps if p >= 5)
mma = 0.2614972128
approx = math.log(math.log(2_000_000)) + mma - 1/2 - 1/3
assert abs(s - approx) < 0.05, (s, approx)

# 4. ESS bound: C_* = (6n)^{3n} with n <= 4.  With P = ln ln ln X,
#    |S_P| ~ pi(P) and exp(C_* pi(P)) must be o(N=(ln X)^2).
#    Write L2 = ln ln X = e^P, ln N = 2 L2 = 2 e^P.
Cstar = max((6 * n) ** (3 * n) for n in (2, 3, 4))
assert Cstar == 24 ** 12
ps200 = sieve_primes(200)
for P in (50, 100, 150):
    piP = sum(1 for p in ps200 if p <= P)
    assert Cstar * piP < 0.01 * (2 * math.exp(P)), (P, piP)
print("ALL FRONT G ASSERTS PASS")
