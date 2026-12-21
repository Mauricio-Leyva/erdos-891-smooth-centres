"""
Independent Python reference for the k=5 (P_5 = 2310) Zsigmondy-CRT engine.

Deliberately written as a FULL-GRID algorithm (one flat array of L^5 cells,
offset-by-offset hit counting), structurally different from the line-resident
Rust engine in erdos891_crt.rs, so that agreement on the exact survivor count
is a genuine cross-check of both implementations.

Kill semantics (same mathematics as Theorems 2-4, generalized to k=5):
  - offsets: +-s*m with s in {2310/2, 2310/3, 2310/5, 2310/7, 2310/11}
    = {1155, 770, 462, 330, 210} and s*m < 2310  ->  46 offsets;
  - CRT kill: offset t is killed at centre c=(2^a,3^b,5^c,7^d,11^e) when at
    least `need` distinct primes q >= 13 with ord_q(p_i) | L divide c+t.
    Since s_j | c+t and omega(s_j) = 4, `need = 2` gives omega(c+t) >= 6 = k+1;
  - Zsigmondy r=2 (L even): exp_j even and all other exponents odd  kills -s_j;
  - Zsigmondy odd r | L:    exp_j == 0 and all other exponents == 1 (mod r)
    kills both +-s_j;
  - a centre survives iff some minimal window of length P_5 contains no killed
    offset (equivalently: some window of length P_5 is clean).

Usage:
    python verify_k5_ref.py            # full battery (L=12,18,24; need=1,2)
    python verify_k5_ref.py 24 2       # single config
Stdlib only.
"""

from __future__ import annotations

import sys
import time
from array import array


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]


def k5_offsets() -> list[int]:
    P = 2310
    s_vals = [P // p for p in (2, 3, 5, 7, 11)]
    assert s_vals == [1155, 770, 462, 330, 210], s_vals
    pos = {s * m for s in s_vals for m in range(1, P // s + 1) if s * m < P}
    offsets = sorted(pos | {-t for t in pos})
    assert len(offsets) == 46, len(offsets)
    return offsets


def verify_k5(L: int, need: int, q_bound: int = 200_000, r_max: int = 100_000) -> tuple[int, int]:
    t0 = time.perf_counter()
    P = 2310
    bases = (2, 3, 5, 7, 11)
    primes = sieve_primes(q_bound)
    qs = [q for q in primes if q >= 13 and all(pow(p, L, q) == 1 for p in bases)]
    odd_r = [r for r in sieve_primes(L) if r >= 3 and L % r == 0]
    offsets = k5_offsets()
    idx = {t: i for i, t in enumerate(offsets)}
    s_vals = [1155, 770, 462, 330, 210]
    bm = [1 << idx[-s] for s in s_vals]
    bp = [1 << idx[s] for s in s_vals]
    total = L**5
    killed = array("Q", [0]) * total  # u64: 46 offset bits
    print(
        f"k=5 L={L} need={need}: qs={qs} odd_r={odd_r} total={total:,} "
        f"[{time.perf_counter() - t0:.1f}s setup]",
        flush=True,
    )

    # ---- CRT kills: count distinct primes q >= 13 dividing c + t per offset ----
    inv_tabs = []
    for q in qs:
        p2 = [pow(2, a, q) for a in range(L)]
        p3 = [pow(3, b, q) for b in range(L)]
        p5 = [pow(5, c, q) for c in range(L)]
        p7 = [pow(7, d, q) for d in range(L)]
        inv = array("i", [0]) * (L**4)
        i = 0
        for a in range(L):
            for b in range(L):
                pa = p2[a] * p3[b] % q
                for c in range(L):
                    pb = pa * p5[c] % q
                    for d in range(L):
                        inv[i] = pow(pb * p7[d] % q, -1, q)
                        i += 1
        pow11: dict[int, list[int]] = {}
        cur = 1
        for e in range(L):
            pow11.setdefault(cur, []).append(e)
            cur = (cur * 11) % q
        inv_tabs.append((q, inv, pow11))

    for t_idx, t in enumerate(offsets):
        hits = bytearray(total)
        for q, inv, pow11 in inv_tabs:
            tgt = (-t) % q
            for abcd in range(L**4):
                ds = pow11.get(tgt * inv[abcd] % q)
                if ds:
                    base = abcd * L
                    for d in ds:
                        hits[base + d] += 1
        bit = 1 << t_idx
        for i in range(total):
            if hits[i] >= need:
                killed[i] |= bit
        del hits
    print(f"  CRT pass done [{time.perf_counter() - t0:.1f}s]", flush=True)

    # ---- Zsigmondy kills ----
    def mark5(a0: int, b0: int, c0: int, d0: int, e0: int, step: int, bits: int) -> None:
        L2, L3, L4 = L * L, L**3, L**4
        for a in range(a0, L, step):
            ao = a * L4
            for b in range(b0, L, step):
                abo = ao + b * L3
                for c in range(c0, L, step):
                    base = abo + c * L2
                    for d in range(d0, L, step):
                        bo = base + d * L
                        for e in range(e0, L, step):
                            killed[bo + e] |= bits

    for j in range(5):
        st = [1, 1, 1, 1, 1]
        st[j] = 0
        if L % 2 == 0:
            mark5(st[0], st[1], st[2], st[3], st[4], 2, bm[j])  # r=2: minus only
        for r in odd_r:
            mark5(st[0], st[1], st[2], st[3], st[4], r, bm[j] | bp[j])  # odd r: both signs
    print(f"  Zsigmondy pass done [{time.perf_counter() - t0:.1f}s]", flush=True)

    # ---- minimal windows of length P over the 46 offsets ----
    win = []
    for n in range(-(P - 1), 1):
        hi = n + P - 1
        wm = 0
        for ti, t in enumerate(offsets):
            if n <= t <= hi:
                wm |= 1 << ti
        win.append(wm)
    uniq = sorted(set(win))
    minimal = [m for m in uniq if not any((m & o) == o and m != o for o in uniq)]
    print(f"  windows: {len(uniq)} distinct, {len(minimal)} minimal", flush=True)

    surv = sum(1 for km in killed if any((km & wm) == 0 for wm in minimal))
    frac = surv / total
    tail = 1.0
    for r in sieve_primes(r_max):
        if r >= 3 and L % r != 0:
            tail *= 1.0 - 5.0 / (r**5)
    coeff = (
        2310.0
        / (120.0 * __import__("math").prod(__import__("math").log(p) for p in bases))
    ) * frac * tail
    print(
        f"  RESULT L={L} need={need}: surv={surv}/{total} = {frac:.8f} | "
        f"tail={tail:.8f} | coeff={coeff:.6f} [{time.perf_counter() - t0:.1f}s]",
        flush=True,
    )
    return surv, total


def main() -> None:
    if len(sys.argv) >= 3:
        verify_k5(int(sys.argv[1]), int(sys.argv[2]))
        return
    # battery: exercises CRT (need=1 and 2), empty-CRT edge case (L=18),
    # r=2 and odd-r Zsigmondy marks, and the window logic.
    for L, need in ((12, 1), (12, 2), (18, 2), (24, 1), (24, 2)):
        verify_k5(L, need)
    print("\n*** K=5 PYTHON REFERENCE BATTERY DONE ***", flush=True)


if __name__ == "__main__":
    main()
