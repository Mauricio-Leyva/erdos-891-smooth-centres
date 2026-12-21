# Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Multi-Core Sweeps for Erdős Problem #891

A unified **verified partial result** on [Erdős Problem #891](https://www.erdosproblems.com/891), which asks whether for every integer $k \ge 2$ and all sufficiently large $n$, the interval $[n, n + P_k)$ (where $P_k = p_1 p_2 \cdots p_k$ is the $k$-th primorial) contains at least one integer $m$ with $\omega(m) > k$ distinct prime factors.

> **Note:** The full conjecture remains **open**. This repository establishes an unconditional general-$k$ density reduction theorem on the count $B_k(X)$ of bad starting points $n \le X$, explicit exact Zsigmondy–CRT bounds for $k = 2, 3, 4$, and certified multi-core sweeps for $k = 2, 3, 4, 5, 6$.

## Summary of Results

### 1. Unconditional Density Bounds on $B_k(X)$

- **Lemma 1 (Smooth-centre reduction & simplex bound, all $k \ge 2$).** Every bad interval $[n, n + P_k)$ contains a unique $p_k$-smooth multiple $c = p_1^{a_1} \cdots p_k^{a_k}$ ($a_i \ge 1$). Hence
  $$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

- **Theorem 1 (General-$k$ Zsigmondy exclusion, all $k \ge 2$).** For **every** integer $k \ge 2$,
  $$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big),$$
  with explicit error term $O_{k, R}((\ln X)^{k-1})$ for any fixed finite cutoff $R \ge 3$.

- **Theorems 2–4 (Exact multi-dimensional Zsigmondy–CRT bounds for $k = 2, 3, 4$).**

| $k$ | $P_k$ | Modulus $L$ | Grid size $L^k$ | CRT primes | Naive simplex const. | Proven Zsigmondy–CRT const. | Eliminated |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **2** | 6 | `15,120` | `228,614,400` | 41 | `3.93959` | **`1.39044`** $+ O(\ln X)$ | **64.71%** |
| **3** | 30 | `240` | `13,824,000` | 8 | `4.07968` | **`2.83574`** $+ O((\ln X)^2)$ | **30.49%** |
| **4** | 210 | `60` | `12,960,000` | 4 | `3.66894` | **`3.28330`** $+ O((\ln X)^3)$ | **10.51%** |

### 2. Certified Multi-Core Sweeps ($k = 2\dots 6$, `unresolved = 0`)

Primality testing uses the first 20 prime bases (up to $71$), which is **100% deterministic** below $3.317 \times 10^{24}$ (Sorenson & Webster, 2017) and a probable-prime test above (with zero false composites, so it can never silently hide a true bad start).

| $k$ | $P_k$ | Range verified | Smooth centres | Bad starts | Last bad $n$ | Last centre $c$ | Primality rigor |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | --- |
| **2** | 6 | $10^{300}$ | 312,497 | 69 | `4,372` | `4,374` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **3** | 30 | $10^{40}$ | 100,460 | 464 | `8,615` | `8,640` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **4** | 210 | $10^{24}$ | 133,426 | 4,575 | `50,841` | `51,030` | **100% deterministic** |
| **5** | 2,310 | $10^{16}$ | 56,157 | 54,792 | `207,900` | `207,900` | **100% deterministic** |
| **6** | 30,030 | $10^{12}$ | 11,598 | 893,250 | `2,404,710` | `2,432,430` | **100% deterministic** |

## Repository Layout

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of Lemma 1, Theorems 1–4, computational methodology, and research note on the 2-generator second-moment route toward $B_k(X) = o_k((\ln X)^k)$.
- [`verify_bounds.py`](verify_bounds.py) — Single unified script verifying Theorems 1, 2, 3, and 4 (`--quick` skips $k = 2, L = 15{,}120$).
- [`verify_sweep_891.py`](verify_sweep_891.py) — Multi-core sweep script reproducing the $k = 2\dots 6$ table above (`unresolved = 0`).
- [`audit_brute_force.py`](audit_brute_force.py) — Independent brute-force $\omega(x)$ sieve audit for $k = 2, 3, 4$, plus direct certificates for all five final bad starts.

## Reproduction

Python 3.9+ standard library only (no external dependencies):

```bash
python3 audit_brute_force.py
python3 verify_bounds.py
python3 verify_sweep_891.py
```

## License

MIT — see [`LICENSE`](LICENSE).
