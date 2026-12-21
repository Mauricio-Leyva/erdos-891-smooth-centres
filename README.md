# Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Multi-Core Sweeps for Erdős Problem #891

A unified **verified partial result** on [Erdős Problem #891](https://www.erdosproblems.com/891), which asks whether for every integer $k \ge 2$ and all sufficiently large $n$, the interval $[n, n + P_k)$ (where $P_k = p_1 p_2 \cdots p_k$ is the $k$-th primorial) contains at least one integer $m$ with $\omega(m) > k$ distinct prime factors.

> **Note:** The full conjecture remains **open**. This repository establishes an unconditional general-$k$ density reduction theorem on the count $B_k(X)$ of bad starting points $n \le X$, exact multi-dimensional Zsigmondy–CRT bounds verified over **42+ billion residue classes** in Rust (`k = 2, 3, 4`), and certified multi-core sweeps for `k = 2, 3, 4, 5, 6`.

## Summary of Results

### 1. Unconditional Density Bounds on $B_k(X)$

- **Lemma 1 (Smooth-centre reduction & simplex bound, all $k \ge 2$).** Every bad interval $[n, n + P_k)$ contains a unique $p_k$-smooth multiple $c = p_1^{a_1} \cdots p_k^{a_k}$ ($a_i \ge 1$). Hence
  $$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

- **Theorem 1 (General-$k$ Zsigmondy exclusion, all $k \ge 2$).** For **every** integer $k \ge 2$,
  $$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big),$$
  with explicit error term $O_{k, R}((\ln X)^{k-1})$ for any fixed finite cutoff $R \ge 3$.

- **Theorems 2–4 (Exact multi-dimensional Zsigmondy–CRT bounds for $k = 2, 3, 4$).**

| $k$ | $P_k$ | Modulus $L$ | Grid size $L^k$ | CRT primes | Naive simplex const. | Proven Zsigmondy–CRT const. | Eliminated | Runtime (12t Rust) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **2** | 6 | `151,200` | `22,861,440,000` | 68 | `3.93959` | **`1.32005`** $+ O(\ln X)$ | **66.49%** | `43.20 s` |
| **3** | 30 | `2,520` | `16,003,008,000` | 21 | `4.07968` | **`2.34411`** $+ O((\ln X)^2)$ | **42.54%** | `49.64 s` |
| **4** | 210 | `240` | `3,317,760,000` | 7 | `3.66894` | **`2.92686`** $+ O((\ln X)^3)$ | **20.23%** | `10.88 s` |

*(Exact surviving counts: `8,147,919,457 / 22,861,440,000` for $k=2$, `9,245,133,466 / 16,003,008,000` for $k=3$, and `2,652,509,064 / 3,317,760,000` for $k=4$.)*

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
- [`erdos891_crt.rs`](erdos891_crt.rs) — Zero-dependency, L1/L2 cache-resident multi-threaded Rust engine (~420–560× faster than Python; cross-checked to the exact integer against `verify_bounds.py`).
- [`verify_bounds.py`](verify_bounds.py) — Independent Python 3.9+ verification of Theorem 1 and smaller moduli (`k=2: 15,120`, `k=3: 240`, `k=4: 60`), used to cross-check `erdos891_crt.rs`.
- [`verify_sweep_891.py`](verify_sweep_891.py) — Multi-core sweep script reproducing the $k = 2\dots 6$ table above (`unresolved = 0`).
- [`audit_brute_force.py`](audit_brute_force.py) — Independent brute-force $\omega(x)$ sieve audit for $k = 2, 3, 4$, plus direct certificates for all five final bad starts.

## Reproduction

```bash
# 1. Compile and run the zero-dependency Rust CRT+Zsigmondy engine (~105s for push)
rustc -O -C target-cpu=native erdos891_crt.rs -o erdos891_crt
./erdos891_crt verify    # exact match with Python in ~0.6s
./erdos891_crt push      # full Theorems 2-4 (42.2B cells in ~104s on 12 threads)

# 2. Independent Python cross-checks and brute-force audit (stdlib only)
python3 audit_brute_force.py
python3 verify_bounds.py --quick
python3 verify_sweep_891.py
```

## License

MIT — see [`LICENSE`](LICENSE).
