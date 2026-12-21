# Unconditional Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Multi-Core Sweeps for Erdős Problem #891

This repository presents a **verified partial result** on [Erdős Problem #891](https://www.erdosproblems.com/891), which asks whether for every integer $k \ge 2$ and all sufficiently large $n$, the interval $[n, n + P_k)$ (where $P_k = p_1 p_2 \cdots p_k$ is the $k$-th primorial) contains at least one integer $m$ with $\omega(m) > k$ distinct prime factors.

> **Note:** The full conjecture remains **open**. This repository establishes an **unconditional, general-$k$ density reduction theorem** on the count $B_k(X)$ of bad starting points $n \le X$, achieves **64.71% elimination** for $k = 2$ and **30.49% elimination** for $k = 3$ via exact 2D/3D Zsigmondy–CRT sieves, and extends verified computational bounds far beyond existing records for $k = 2, 3, 4, 5, 6$.

## Main Results

### 1. Theoretical (Unconditional)

- **Lemma 1 (Smooth-centre reduction & simplex bound, all $k \ge 2$).** Every bad interval $[n, n + P_k)$ contains a unique $p_k$-smooth multiple $c = p_1^{a_1} \cdots p_k^{a_k}$ ($a_i \ge 1$). Consequently,
  $$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

- **Theorem 1 (General-$k$ Zsigmondy exclusion, all $k \ge 2$).** For **every** integer $k \ge 2$,
  $$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big),$$
  and for any fixed finite cutoff $R \ge 3$ the error term improves to $O_{k, R}((\ln X)^{k-1})$.

- **Theorem 2 (Exact Zsigmondy–CRT bound for $k = 2$, $L = 15{,}120$).** Combining exact periodic CRT sieving modulo $L = 15{,}120$ across 41 primes with algebraic/Zsigmondy kills (including $r = 2, 3, 5, 7$, $r^2$, $2r$, and $r_1 r_2$ on $t = \pm 1$) plus the independent tail $\prod_{11 \le r \le 10^5}(1 - 2/r^2)$ eliminates **64.71%** of all $3$-smooth centres $2^a 3^b$ unconditionally:
  $$B_2(X) \le 1.39044\,(\ln X)^2 + O(\ln X)$$
  (down from the naive simplex constant $3.93959$, and improving our v1 bound $1.60263$ at $L = 2{,}160$).

- **Theorem 3 (Exact 3D Zsigmondy–CRT bound for $k = 3$, $L = 240$).** Applying an exact 3D sieve in $(\mathbb{Z}/240\mathbb{Z})^3$ (`13,824,000` cells) over the 14 offsets sharing 2 primes with $30$ ($\pm 6, \pm 10, \pm 12, \pm 15, \pm 18, \pm 20, \pm 24$) plus the independent tail $\prod_{7 \le r \le 10^5}(1 - 3/r^3)$ eliminates **30.49%** of all $5$-smooth centres $2^a 3^b 5^c$ unconditionally:
  $$B_3(X) \le 2.83574\,(\ln X)^3 + O\big((\ln X)^2\big)$$
  (down from the naive simplex constant $4.07968$).

### 2. Computational (12-thread sweep + brute-force audit)

All sweeps finished with **`unresolved = 0`**, using exact window pruning and a factoring-free prime-power test (`Miller–Rabin + exact integer roots`). Primality testing uses the first 20 prime bases (up to $71$), which is **100% deterministic** below $3.317 \times 10^{24}$ (Sorenson & Webster, 2017) and a probable-prime test above (with zero false composites, so it can never silently hide a true bad start).

| $k$ | $P_k$ | Range verified | Smooth centres | Bad starts | Last bad $n$ | Last centre $c$ | Primality rigor |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | --- |
| **2** | 6 | $10^{300}$ | 312,497 | 69 | `4,372` | `4,374` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **3** | 30 | $10^{40}$ | 100,460 | 464 | `8,615` | `8,640` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **4** | 210 | $10^{24}$ | 133,426 | 4,575 | `50,841` | `51,030` | **100% deterministic** |
| **5** | 2,310 | $10^{16}$ | 56,157 | 54,792 | `207,900` | `207,900` | **100% deterministic** |
| **6** | 30,030 | $10^{12}$ | 11,598 | 893,250 | `2,404,710` | `2,432,430` | **100% deterministic** |

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of Lemma 1, Theorems 1–3, computational methodology, and a research note on the 2-generator second-moment route toward $B_k(X) = o_k((\ln X)^k)$.
- [`verify_crt_zsigmondy.py`](verify_crt_zsigmondy.py) — Fast (~9 s) verification of Theorem 1 products ($k = 2\dots 6$) and the v1 $L = 2160$ $k = 2$ bound (`1.60263`).
- [`verify_v2_bounds.py`](verify_v2_bounds.py) — Verification of Theorem 2 ($k = 2, L = 15{,}120$, ~200 s on 10 workers) and Theorem 3 ($k = 3, L = 240$, ~18 s).
- [`verify_sweep_891.py`](verify_sweep_891.py) — Multi-core sweep script reproducing the table above (~67 s on 12 threads; standard library only).
- [`audit_brute_force.py`](audit_brute_force.py) — Independent brute-force $\omega(x)$ sieve audit for $k=2$ ($n \le 10^4$), $k=3$ ($n \le 1.5\times 10^4$), $k=4$ ($n \le 6\times 10^4$), plus direct certificates for all five final bad starts (~1 s).

## Reproduction

Python 3.9+ only (no external dependencies):

```bash
python3 audit_brute_force.py
python3 verify_crt_zsigmondy.py
python3 verify_v2_bounds.py
python3 verify_sweep_891.py
```

## License

MIT — see [`LICENSE`](LICENSE).
