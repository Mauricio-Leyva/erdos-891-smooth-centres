# Unconditional Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Multi-Core Sweeps for Erdős Problem #891

This repository presents a **verified partial result** on [Erdős Problem #891](https://www.erdosproblems.com/891), which asks whether for every integer $k \ge 2$ and all sufficiently large $n$, the interval $[n, n + P_k)$ (where $P_k = p_1 p_2 \cdots p_k$ is the $k$-th primorial) contains at least one integer $m$ with $\omega(m) > k$ distinct prime factors.

> **Note:** The full conjecture remains **open**. This repository establishes an **unconditional, general-$k$ density reduction theorem** on the count $B_k(X)$ of bad starting points $n \le X$, sharpens $k = 2$ by **59.32%** using an exact Zsigmondy–CRT sieve, and extends verified computational bounds far beyond existing records for $k = 2, 3, 4, 5, 6$.

## Main Results

### 1. Theoretical (Unconditional, All $k \ge 2$)

- **Lemma 1 (Smooth-centre reduction & simplex bound).** Every bad interval $[n, n + P_k)$ contains a unique $p_k$-smooth multiple $c = p_1^{a_1} \cdots p_k^{a_k}$ ($a_i \ge 1$). Consequently,
  $$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

- **Theorem 1 (General-$k$ Zsigmondy exclusion).** For **every** integer $k \ge 2$,
  $$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big),$$
  and for any fixed finite cutoff $R \ge 3$ the error term improves to $O_{k, R}((\ln X)^{k-1})$.

- **Theorem 2 (Explicit Zsigmondy–CRT bound for $k = 2$).** Combining Zsigmondy exclusion with an exact periodic CRT sieve modulo $L = 2160$ across 21 primes $\mathcal{Q} = \{5, 7, \dots, 15121\}$ eliminates **59.32%** of all infinitely many $3$-smooth centres $2^a 3^b$ unconditionally:
  $$B_2(X) \le 1.60263\,(\ln X)^2 + O(\ln X)$$
  (improving the naive simplex bound $3.93959\,(\ln X)^2 + O(\ln X)$ by nearly $60\%$).

### 2. Computational (12-thread sweep + brute-force audit)

All sweeps finished with **`unresolved = 0`**, using exact window pruning and a factoring-free prime-power test (`Miller–Rabin + exact integer roots`). Primality testing uses the first 20 prime bases (up to $71$), which is **100% deterministic** below $3.317 \times 10^{24}$ (Sorenson & Webster, 2017) and a probable-prime test above (with zero false composites, so it can never silently hide a true bad start).

| $k$ | $P_k$ | Range verified | Smooth centres | Bad starts | Last bad $n$ | Last centre $c$ | Primality rigor |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | --- |
| **2** | 6 | $10^{300}$ | 312,497 | 69 | `4,372` | `4,374` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **3** | 30 | $10^{40}$ | 100,460 | 464 | `8,615` | `8,640` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **4** | 210 | $10^{24}$ | 133,426 | 4,575 | `50,841` | `51,030` | **100% deterministic** |
| **5** | 2,310 | $10^{16}$ | 56,157 | 54,792 | `207,900` | `207,900` | **100% deterministic** |
| **6** | 30,030 | $10^{12}$ | 11,598 | 893,250 | `2,404,710` | `2,432,430` | **100% deterministic** |

*(For $k = 2$, $n$ up to $10^{300} - 6$ and $k = 3$, $n$ up to $10^{40} - 30$ extend previous tracked ranges of $10^{30}$ and $10^{12}$, respectively; $k = 4, 5, 6$ had no tracked baselines.)*

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of Lemma 1, Theorem 1, Theorem 2, and computational methodology.
- [`verify_crt_zsigmondy.py`](verify_crt_zsigmondy.py) — Deterministic verification of Theorem 1's Euler-type products ($k = 2\dots 6$) and Theorem 2's exact $L = 2160$ Zsigmondy–CRT bound (~8 s).
- [`verify_sweep_891.py`](verify_sweep_891.py) — Multi-core sweep script reproducing the entire table above (~67 s on 12 threads; standard library only).
- [`audit_brute_force.py`](audit_brute_force.py) — Independent brute-force $\omega(x)$ sieve audit for $k=2$ ($n \le 10^4$), $k=3$ ($n \le 1.5\times 10^4$), $k=4$ ($n \le 6\times 10^4$), plus direct certificates for all five final bad starts (~1 s).

## Reproduction

Python 3.9+ only (no external dependencies):

```bash
python3 audit_brute_force.py
python3 verify_crt_zsigmondy.py
python3 verify_sweep_891.py
```

## License

MIT — see [`LICENSE`](LICENSE).
