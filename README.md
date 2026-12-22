# Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Multi-Core Sweeps for Erdős Problem #891

A unified **verified partial result** on [Erdős Problem #891](https://www.erdosproblems.com/891), which asks whether for every integer $k \ge 2$ and all sufficiently large $n$, the interval $[n, n + P_k)$ (where $P_k = p_1 p_2 \cdots p_k$ is the $k$-th primorial) contains at least one integer $m$ with $\omega(m) > k$ distinct prime factors.

> **Review status:** Rated **`PARTIAL`** by *Erdős Problem a Day* (reference `9n4ceg`, submitted from commit `1f29468`, 2026-12-22): [erdosproblemaday.com/submission/9n4ceg](https://erdosproblemaday.com/submission/9n4ceg). The reviewer independently re-derived Lemma 1 and reproduced the bad-start counts and last values for $k = 3$ through $6$ with their own sieve; the Rust engine and Lean 4 files were not run/built in the reviewer's environment.

> **Note:** The full conjecture remains **open**. This repository establishes an unconditional general-$k$ density reduction theorem on the count $B_k(X)$ of bad starting points $n \le X$, exact multi-dimensional Zsigmondy–CRT bounds verified over **486 billion residue classes** in the `cert891` certification battery alone (`k = 2, 3, 4, 5`), certified multi-core sweeps for `k = 2, 3, 4, 5, 6, 7` (first `k = 7` record: to $10^{14}$, validated by independent sieve `audit7`), a **verified Lean 4 + mathlib formalization** of the combinatorial core (`lean/`: Lemma 1, offset/square lemmas, Lemma A1, Corollary A1b, the 455-fact, and key witnesses — zero `sorry`, zero `native_decide`, standard axioms only), heuristic/reduction analyses (`FRONT_A_891.md`, `FRONT_D_891.md`), and a Lean 4 feasibility assessment for the remaining Zsigmondy/enumeration layers (`FRONT_C_891.md`).

## Summary of Results

### 1. Unconditional Density Bounds on $B_k(X)$

- **Lemma 1 (Smooth-centre reduction & simplex bound, all $k \ge 2$).** Every bad interval $[n, n + P_k)$ contains a unique $p_k$-smooth multiple $c = p_1^{a_1} \cdots p_k^{a_k}$ ($a_i \ge 1$). Hence
  $$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

- **Theorem 1 (General-$k$ Zsigmondy exclusion, all $k \ge 2$).** For **every** integer $k \ge 2$,
  $$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big),$$
  with explicit error term $O_{k, R}((\ln X)^{k-1})$ for any fixed finite cutoff $R \ge 3$.

- **Theorems 2–5 (Exact multi-dimensional Zsigmondy–CRT bounds for $k = 2, 3, 4, 5$).**

| $k$ | $P_k$ | Modulus $L$ | Grid size $L^k$ | CRT primes | Naive simplex const. | Proven Zsigmondy–CRT const. | Eliminated | Runtime (12t Rust) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **2** | 6 | `151,200` | `22,861,440,000` | 68 | `3.93959` | **`1.32005`** $+ O(\ln X)$ | **66.49%** | `43.20 s` |
| **3** | 30 | `2,520` | `16,003,008,000` | 21 | `4.07968` | **`2.34411`** $+ O((\ln X)^2)$ | **42.54%** | `49.64 s` |
| **4** | 210 | `240` | `3,317,760,000` | 7 | `3.66894` | **`2.92686`** $+ O((\ln X)^3)$ | **20.23%** | `10.88 s` |
| **5** | 2,310 | `144` | `61,917,364,224` | 5 | `3.36615` | **`2.89173`** $+ O((\ln X)^4)$ | **14.09%** | (see `cert891`) |

*(Exact surviving counts: `8,147,919,457 / 22,861,440,000` for $k=2$, `9,245,133,466 / 16,003,008,000` for $k=3$, `2,652,509,064 / 3,317,760,000` for $k=4$, and `53,294,729,472 / 61,917,364,224` for $k=5$.)*

- **Improved Runs (certified 2026-12-21 by `cert891`, exact counts re-asserted).** Sharper constants for $k=2$ and $k=4$:

| Config | Survivors / total | Surviving density | $B_k$ constant | vs. baseline |
| ---: | --- | ---: | ---: | --- |
| $k=2$, $L=302400$ | 32,389,408,459 / 91,445,760,000 | 0.332993 | `1.311857` $\cdot(\ln X)^2$ | |
| $k=2$, $L=453600$ | 72,389,035,637 / 205,752,960,000 | 0.330767 | **`1.303088`** $\cdot(\ln X)^2$ | improves Thm 2 |
| $k=4$, $L=360$ | 12,775,159,128 / 16,796,160,000 | 0.758935 | **`2.784491`** $\cdot(\ln X)^4$ | improves Thm 4 |
| $k=4$, $L=540$ | 67,444,263,774 / 85,030,560,000 | 0.791441 | `2.903751` $\cdot(\ln X)^4$ | |
| $k=5$, $L=120$, req=2 | 23,553,062,720 / 24,883,200,000 | 0.946214 | `3.185101` $\cdot(\ln X)^5$ | |
| $k=5$, $L=144$, req=2 | 53,294,729,472 / 61,917,364,224 | 0.859063 | **`2.891734`** $\cdot(\ln X)^5$ | Theorem 5 |

### 2. Certified Multi-Core Sweeps ($k = 2\dots 7$, `unresolved = 0`)

Primality testing uses the first 20 prime bases (up to $71$) — strictly stronger than the 13 bases ($\le 41$) that are **100% deterministic** below $\psi_{13} = 3.317 \times 10^{24}$ (Theorem 1.1 of Sorenson & Webster, 2017, arXiv:1509.00864) — and a probable-prime test above (with zero false composites, so it can never silently hide a true bad start).

Initial certified sweep (`verify_sweep_891.py`), extended by the 11-rung ladder (`sweep_push_891.py`, 2026-12-21, `2474 s`, every rung `unresolved = 0`; bad sets invariant across heights within each $k$):

| $k$ | $P_k$ | Range verified | Smooth centres | Bad starts | Last bad $n$ | Last centre $c$ | Primality rigor |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | --- |
| **2** | 6 | $10^{300}$ | 312,497 | 69 | `4,372` | `4,374` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **3** | 30 | $10^{40}$ | 100,460 | 464 | `8,615` | `8,640` | Det. $\le 3.317\times 10^{24}$; prob. above |
| **4** | 210 | $10^{24}$ | 133,426 | 4,575 | `50,841` | `51,030` | **100% deterministic** |
| **5** | 2,310 | **$10^{24}$** *(initial: $10^{16}$)* | 519,993 | 54,792 | `207,900` | `207,900` | **100% deterministic** |
| **6** | 30,030 | **$10^{20}$** *(initial: $10^{12}$)* | 436,292 | 893,250 | `2,404,710` | `2,432,430` | **100% deterministic** |
| **7** | 510,510 | **$10^{14}$** *(first record)* | 32,420 | 16,313,640 | `38,858,820` | `39,309,270` | **100% deterministic** |

*(For `k = 7`, `16,313,640 = 9,189,180` automatic band below the first $\omega \ge 8$ integer `9,699,690` plus `7,124,460` sporadic survivors. Validated by `selfcheck`, `smoke7`, and `audit7` — independent $\omega$-sieve set-identical to $10^7$.)*

### 3. Lean 4 + mathlib Formalization (`lean/`, verified 2026-12-21)

Pinned to `leanprover/lean4:v4.37.1` and `mathlib4` `v4.37.1` (`lake-manifest.json` committed). Compiled cleanly with `lake build` (`18455` jobs, 0 errors); `#print axioms` confirms every theorem below depends strictly on `[propext, Classical.choice, Quot.sound]` (no `sorry`, no custom axioms, no `native_decide`):

| Module | Theorems verified |
| --- | --- |
| [`lean/Erdos891/Basic.lean`](lean/Erdos891/Basic.lean) | `existsUnique_multiple_in_Ico`, `lemma1_smooth_centre` (general $k$), `lemma1_card_bound` ($B_k(X) \le P \cdot \#\text{centres}$), `window_contains_offset`, `r2_kill_minus_offset` ($r=2$ algebraic kill rule) |
| [`lean/Erdos891/FrontA.lean`](lean/Erdos891/FrontA.lean) | `lemma_A1` ($B_2(X) \le D(X) + 5M(X+5)$), `cor_A1b_D` ($D(X) \le M_{+1}(X)$), `cor_A1b` ($B_2(X) \le M_{+1}(X) + 5M(X+5)$) |
| [`lean/Erdos891/Witnesses.lean`](lean/Erdos891/Witnesses.lean) | `omega_455`, `fact_455_below` (all $m \equiv 5 \pmod 6 < 455$ have $\omega \le 2$), `bad_k2_4372`, `not_bad_k2_4373`, `omega_8645_ge_4`, `omega_9699690_ge_8` |

*(Not formalized in Lean: Zsigmondy's theorem — absent from `mathlib` — and the multi-billion-cell exact CRT counts for Theorems 2–5, which remain verified by the Rust engine and independent Python references; see [`FRONT_C_891.md`](FRONT_C_891.md).)*

## Repository Layout

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of Lemma 1, Theorems 1–5, the improved-runs section, computational methodology, and research note on the 2-generator second-moment route toward $B_k(X) = o_k((\ln X)^k)$.
- [`FRONT_A_891.md`](FRONT_A_891.md) — $k=2$ reduction $B_2(X) \le D(X) + 5\,M(X+5) \le M_{+1}(X) + 5\,M(X+5)$ toward $B_2(X) = o((\ln X)^2)$: Lemma A1, Corollary A1b, conditional Theorem A2, $M$ and $M_{+1}$ data to $10^{18}$, subgroup diagnostic (`155` obstructed primes $p \le 10^4$), triangle $\mathbb{E}[\ln\ln c]$ baseline resolution, GRH gap analysis, auditor notes.
- [`FRONT_C_891.md`](FRONT_C_891.md) — Lean 4 + mathlib formalization feasibility: what is easy (Lemma 1, CRT rules, small-$L$ counts), the bottlenecks (Zsigmondy absent from mathlib; 22B+-cell enumerations), and a P0–P6 roadmap with effort estimates.
- [`FRONT_D_891.md`](FRONT_D_891.md) — Analytical note beyond $O((\ln X)^2)$: heuristic Poisson-tail shape $M \sim 0.581588\,(\ln X)(\ln\ln X)^2$, why no unconditional improvement is currently reachable, and speculative routes S1–S3.
- [`erdos891_crt.rs`](erdos891_crt.rs) — Zero-dependency, L1/L2 cache-resident multi-threaded Rust engine (~420–560× faster than Python; cross-checked to the exact integer against `verify_bounds.py`). Modes: `verify` (regression), `push` (Theorems 2–4), `k5verify` ($k=5$ vs. Python reference), `k5 <L>`, `k2big <L>`, `k4x <L>...`, `cert891` (certification battery: re-asserts all 6 production configs exactly).
- [`verify_bounds.py`](verify_bounds.py) — Independent Python 3.9+ verification of Theorem 1 and smaller moduli (`k=2: 15,120`, `k=3: 240`, `k=4: 60`), used to cross-check `erdos891_crt.rs`.
- [`verify_k5_ref.py`](verify_k5_ref.py) — Independent full-grid Python reference for $k=5$; its expected counts are baked into the `k5verify` asserts (Rust == Python on 5 configs).
- [`verify_sweep_891.py`](verify_sweep_891.py) — Multi-core sweep script reproducing the initial $k = 2\dots 6$ records (`unresolved = 0`).
- [`sweep_push_891.py`](sweep_push_891.py) — Extended 11-rung sweep harness importing the certified procedures from `verify_sweep_891.py` (`k = 5 \to 10^{24}`, `k = 6 \to 10^{20}`, first `k = 7` record to $10^{14}$), with `selfcheck`, `smoke7`, and independent-sieve `audit7`. Evidence: [`results_sweep_push.json`](results_sweep_push.json), `selfcheck_log.txt`, `audit7_log.txt`, `push_log.txt`.
- [`audit_brute_force.py`](audit_brute_force.py) — Independent brute-force $\omega(x)$ sieve audit for $k = 2, 3, 4$, plus direct certificates for all five final bad starts.
- [`scripts/`](scripts/) — Self-contained stdlib verification and diagnostic scripts: `verify_frontA.py`, `explore_891_frontA.py`, `measure_Mplus1_891.py`, `results_Mplus1_891.json`, `omega_plus1_diagnostic.py`, `verify_frontD.py`, and `verify_sweep_push_891.py`.

## Reproduction

```bash
# 1. Compile and run the zero-dependency Rust CRT+Zsigmondy engine
rustc -O -C target-cpu=native erdos891_crt.rs -o erdos891_crt
./erdos891_crt verify      # regression: exact match with Python on Theorems 2-4 (0.6s)
./erdos891_crt push        # full Theorems 2-4 (42.2B cells in ~104s on 12 threads)
./erdos891_crt k5verify    # k=5 vs independent Python reference (5 configs)
./erdos891_crt k5 144      # Theorem 5 production run (61.9B cells)
./erdos891_crt k2big 453600   # improved k=2 run (205.8B cells)
./erdos891_crt k4x 360 540    # improved k=4 runs
./erdos891_crt cert891     # certification battery: all 6 production configs (~27 min)

# 2. Independent Python cross-checks and brute-force audit (stdlib only)
python3 audit_brute_force.py
python3 verify_bounds.py --quick
python3 verify_sweep_891.py
python3 sweep_push_891.py selfcheck
python3 sweep_push_891.py audit7

# 3. Verification batteries for the extended sweeps, Front A, and Front D (stdlib only)
python3 scripts/verify_sweep_push_891.py
python3 scripts/verify_frontA.py --ap1e6
python3 scripts/measure_Mplus1_891.py
python3 scripts/omega_plus1_diagnostic.py 10000
python3 scripts/verify_frontD.py
# 4. Verify the Lean 4 + mathlib formalization (zero sorry, standard axioms only)
cd lean && lake exe cache get && lake build
```

## Addendum — continuations 3–5 (2026-12-21, additive on top of `1f29468`)

Added on top of the `9n4ceg` submission snapshot (`1f29468`, history untouched):

- **Front E — 2-generator second moment:** [`FRONT_E_891.md`](FRONT_E_891.md) + `frontE_891.rs` + `scripts/verify_frontE.py` + `scripts/results_frontE_Q1e5..Q1e8.json`. Exact $\lambda(q,p)=\log_4(9)$ collision measurements up to $Q=10^8$, split into small/medium/large $p$-ranges; numerical evidence only; the medium-range wall is located precisely and literature-checked.
- **Independent Rust sweep engine:** `erdos891_sweep.rs` (zero dependencies, dynamic work-stealing fixing the F12 chunk imbalance, real progress, 128-bit Montgomery arithmetic, deterministic below $\psi_{13}$) + `scripts/verify_rust_sweep.py` + `scripts/results_rust_*.json`. Re-verifies all three certified records exactly and pushes $k=6$ and $k=7$ to $10^{24}$ (100% deterministic; `unresolved = 0`).
- **Lean 4:** `lean/Erdos891/CRT.lean` (general CRT kill rule), `lean/Erdos891/K2AllWitnesses.lean` (all 69 listed $k=2$ bad starts are bad), and `lean/Erdos891/FrontF.lean` (`M_RP_dvd_lcm`, `M_RP_le_pow_pi`, `residual_prime_gt_R`, `lemma2_quot_one_or_prime`), all with zero `sorry`, zero `native_decide`, standard axioms only.
- **Front F (theory only):** [`FRONT_F_891.md`](FRONT_F_891.md) + `scripts/verify_frontF_bounds.py` — Turán–Kubilius/conditioning/Chebyshev route; proves the unconditional partial lemma that $R=P/\ln\ln P$ kills the residual collision sum $E_M\ll(\ln\ln P)^2/\ln P$, and isolates the remaining class-concentration/Erdős–Kac wall (Hypothesis H-class).
- **Front G (theory only):** [`FRONT_G_891.md`](FRONT_G_891.md) + `scripts/verify_frontG.py` — simultaneous 6-window sieve (shape conditional on quasi-independence; positive gluing factor blocks upper bound), divergent-density exclusion families (no codim-1 algebraic family; CRT not independent), and ESS/$S$-unit partial bound: $P$-smooth $c\pm1$ centres are $\le(\ln X)^{o(1)}$, while moving large primes defeat ESS/Baker.

Logs and full details are in `scripts/*_log.txt`.

## License

MIT — see [`LICENSE`](LICENSE).
