# Front C — Lean 4 Formalization Feasibility (Erdős #891)

**Date:** 2026-12-21
**Update (2026-12-21, implemented):** Phases P0–P1 (plus the 455-fact and key witnesses) are now **built and verified** in [`lean/`](lean/) on `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1` (`lake build` exit 0, 18,455 jobs, 14 theorems checked with `#print axioms` — strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`): `Basic.lean` (`lemma1_smooth_centre`, `lemma1_card_bound`, `window_contains_offset`, `r2_kill_minus_offset`), `FrontA.lean` (`lemma_A1`, `cor_A1b_D`, `cor_A1b`), and `Witnesses.lean` (`omega_455`, `fact_455_below`, `bad_k2_4372`, `not_bad_k2_4373`, `omega_8645_ge_4`, `omega_9699690_ge_8`). The original feasibility assessment below remains accurate for the unformalized parts (Zsigmondy and Theorems 2–5's multi-billion-cell enumerations).
**Original scope (before P0–P1):** can Lemma 1, Theorems 1–4, and the certified-sweep data be formalized in Lean 4 + mathlib? Honest effort estimates, bottleneck analysis.

---

## C.0 Inventory of what exists (2026-12-21)

| Component | Lean/mathlib status | Evidence |
|---|---|---|
| Zsigmondy (Bang–Zsigmondy) theorem | **NOT FOUND** in mathlib | Web search 2026-12-21 returned no mathlib PR; only roadmap mentions (TauCetiProject/TauCetiRoadmap lists it as a *goal*), third-party formalizations, and an agda-groups issue. mathlib's `NumberTheory/` tree checked via GitHub API: no `Zsigmondy.lean`. **This is the single biggest bottleneck.** |
| CRT for coprime moduli | Yes: `Nat.chineseRemainder`, `ZMod.prodEquiv`, ideals `Ideal.chineseRemainderOfFinsupp` | mathlib |
| Multiplicative order | Yes: `orderOf`, `IsUnit.orderOf_dvd_of_pow_eq_one`, etc. | mathlib |
| Smooth numbers / factorization | Yes: `Nat.factorization`, `Nat.primeFactorsList`, `ArithmeticFunction` | mathlib |
| Binomial coefficients / divisibility | Yes: `Nat.choose`, `padicValNat` | mathlib |
| Lattice-point counting in simplices | **No direct tooling** (Ehrhart theory, Brion–Larson type results are absent) | mathlib has `Finset.card` machinery but no volume/dedekind-sum theory |
| Analytic number theory (PNT, Mertens) | Partial: `ArithmeticFunction`, some PNT-adjacent results in `Mathlib/NumberTheory/`; **no full PNT with error terms usable here** | — |

## C.1 What is EASY to formalize (est. days, not weeks)

1. **Lemma 1 (simplex bound), combinatorial half.**
   Statement: for distinct primes $p_1 < \dots < p_k$ and the map
   $(\varepsilon_1,\dots,\varepsilon_k) \mapsto \sum_i \varepsilon_i \log p_i$,
   the number of subset-sums landing in $[Y, Y+H]$ with $H = o(Y/\text{polylog})$ is $O_k(1)$ *provided* the log-gaps exceed $H$; the full version (the "simplex" counting bound $\prod (\text{stuff})$) is a finite combinatorial lemma about $\{0,1\}^k$ images.
   In Lean: `Finset` over `Fin k → Bool`, `Nat.log`-free formulation using integer exponents $a_i$ with $\sum a_i \log p_i \le \log Y$ ⟺ $p^{a}$ divisibility style bound.
   **Difficulty: easy.** `Finset.card_filter`, monotonicity of partial sums, induction on $k$. The real content (gap > H ⟹ at most one subset-sum per interval) is a one-line pigeonhole.
   **Estimate: 1–2 days for the clean version.**

2. **The CRT sieve bookkeeping (Lemma 1's complement: kill-rules).**
   Statements like "if $q$ is a CRT prime for $L$ with orders dividing $L$, then the $2^k \cdot k$ offsets $\pm s \cdot q^0$ are all divisible by some $p \le k$" reduce to `Nat.Coprime`, `orderOf_dvd_iff_pow_eq_one`, and `Nat.Prime.dvd_mul`.
   **Estimate: 2–4 days** (fiddly but mechanical; the `Nat.ModEq` API is mature).

3. **The k=5 exact enumeration as a `decide`-able finite check** (small $L$ only).
   For $L = 12, 24$ the grids have $12^5 \approx 2.5 \cdot 10^5$ and $24^5 \approx 8 \cdot 10^6$ cells — Lean's kernel can brute-force these with `native_decide` or `decide` on a `Finset.filter` (minutes, not hours).
   **Estimate: 1 day** (mostly plumbing: encode the grid as `Fin 5 → Fin L`, factor each $n + \Delta$ via `Nat.factors`, compare $\omega \le k$).

## C.2 What is HARD (the bottlenecks)

### C.2.1 Zsigmondy's theorem (the wall for Theorem 1)

Theorem 1 needs: for $a > b \ge 1$ coprime, $n \ge 3$ (with exceptions $2^6-1$, $a=2,b=1,n=6$, etc.), $a^n - b^n$ has a primitive prime divisor $q$ (one with $q \nmid a^j - b^j$ for $j < n$), and $q \equiv 1 \pmod n$ (or $q \mid n$ in the exception case). Our use needs it for $a = p_i + 1$, $b = 1$ (i.e. $p_i + 1 \to p_i$), $n = L$ large.

**mathlib does not have it** (checked 2026-12-21). Formalizing Zsigmondy from scratch is a *major* project:
- standard proofs go through cyclotomic polynomials $\Phi_n$ and the order of $a$ mod $q$;
- mathlib HAS cyclotomic polynomials (`Mathlib/RingTheory/Cyclotomic/Basic.lean` etc. — `cyclotomic.denominator`, eval lemmas, Gauss), but no proof that $\Phi_n(a) \equiv 0 \pmod q \Rightarrow \operatorname{ord}_q(a) = n$ in full generality;
- the exceptional cases ($n = 1, 2, 6$; $a = 2b$... ) each need case analysis.

**Estimate: 3–6 weeks of focused work** for a clean, fully-verified Zsigmondy (this is comparable to a mathlib PR-sized contribution; independent third-party Lean formalizations exist on vixra/TauCeti roadmaps but none are in mathlib as of today).
**Alternative for Theorem 1 specifically:** we only need Zsigmondy for the *finite* family $(p_i+1)^L - 1$, $i \le k$, with $L$ a fixed production value (144, 240, 360, ...). One could **axiomatize it** (`axiom zsigmondy_for_production_L`) or **verify it per-$L$ by certified computation** (each $q$-admissible check is a small primality + order computation — `Nat.Prime` + `orderOf` are decidable). The per-$L$ computational route is honest and **~1 week**.

### C.2.2 Theorem 2/4's exact enumeration (the 22-billion-cell wall)

Theorem 2 asserts $B_2 \le 1.32005 (\ln X)^2$ via the *exact* count of survivors over the full CRT-admissible grid ($L = 151200$: $228{,}614{,}400$ cells... actually $68$ primes, grid size $\prod$). The count $85{,}823{,}472 / 228{,}614{,}400$ was produced by the Rust engine (`verify`/`push` modes) in minutes. In Lean:
- a naive `decide` over $2.3 \cdot 10^8$ cells, each needing a factorization of a ~10-digit number: **hopeless** (Lean's kernel would take weeks-to-months even at 10 µs/cell — and factorization in Lean is `Nat.factors`, which is trial division).
- **Realistic Lean route: trust-but-verify via a small certificate.** Formalize the *invariants* the engine checks (survivor criterion = $\omega(n + \Delta_i) \le k$ for all $i$, with the CRT-admissible structure), and have the Lean proof *invoke* the certified counts as `native_decide` on a precomputed `Finset` of survivors... still too big.
- **Cleanest honest route:** keep the enumeration in Rust (externally certified), formalize the *reduction* (the engine's survivor criterion ⟹ the constant), and state the exact counts as theorems with `sorry`-free but **external** evidence (a Lean `#eval` bridge is not available; one would use `Lean.ofReduceBool` on a *compressed* certificate). **This is a research project in itself** (verified-kernel big-integer certificates, à la Lean's `GMP` bridge in mathlib's `Nat` — mathlib has `Nat.testBit` etc. but no external-cert bridge).
- **Estimate: 4–8 weeks** for the k=2 theorem alone; the k=4/k=5 versions are worse.

### C.2.3 The analytic side (Front A's $o((\ln X)^2)$)

Even *if* $(S_{-1}) \land (S_{+1})$ were proven, the reduction $B_2(X) \le D(X) + 5M(X+5) \le M_{+1}(X) + 5M(X+5)$ is pure combinatorics (easy). The hard part is the analytic input:
- $M(X)$ counts 3-smooth numbers with $\omega(c-1) \le 2$; the "expected" density argument needs a uniform distribution of $\omega(2^a 3^b - 1)$ over the $469 \cdot 1081 \cdot \ldots$ values — **no such equidistribution theorem exists**, even conditionally (this is a deep open problem about values of $\omega$ at shifted smooth numbers).
- **Front C verdict on Front A: NOT formalizable as stated.** The honest Lean target is the *conditional* theorem: "assuming the Hardy–Littlewood-type heuristic with error $O((\ln X)^{1-\delta})$, $M(X) = o((\ln X)^2)$" — which requires formalizing the heuristic itself (not standard math).

## C.3 Recommended formalization roadmap (if pursued)

| Phase | Target | Effort | Notes |
|---|---|---|---|
| P0 | Install elan + lean 4.x + mathlib (via `lake`) | 1 day | Needs network; Windows supported |
| P1 | Lemma 1 (combinatorial half) + CRT kill-rules | 3–5 days | Clean win; no Zsigmondy needed |
| P2 | k=5 exact counts for $L \in \{12, 24\}$ via `decide` | 1–2 days | Matches `verify_k5_ref.py` expected values (baked asserts) |
| P3 | Zsigmondy for the production families (per-$L$ certified, axiom-free) | 1–2 weeks | Avoids the full theorem; honest per-instance verification |
| P4 | Theorem 1 via P3 + formalized reduction | 1 week | Theorem 1 becomes a theorem-with-computational-input |
| P5 | Theorems 2/4/5 exact constants | **4–8+ weeks each** | Requires external-cert bridge or re-derivation; likely deferred |
| P6 | Front A conditional statement | open | Needs the analytic input formalized — currently out of scope |

## C.4 Theorem-level feasibility summary

- **Lemma 1:** ✅ feasible, easy (days).
- **Theorem 1 (Zsigmondy product):** ⚠️ feasible *per production $L$* with computational Zsigmondy (~2 weeks); full Zsigmondy in Lean is a 3–6 week project on its own.
- **Theorems 2/4 (exact constants):** ❌ not feasible by brute force in the Lean kernel; needs the Rust engine as an external oracle or a formalized cert-bridge. Recommend keeping the engine as the source of truth and formalizing only the reduction.
- **Theorem 5 ($k=5$, $L=144$):** ❌ same wall as Theorems 2/4, plus 61.9 B cells.
- **Certified sweeps ($10^{16}$–$10^{300}$):** ❌ infeasible in Lean (the sweeps are the whole point of the Rust engine). Their Lean counterpart would be a *witness certificate* (list of bad starts + per-start factorization proofs), which is ~`B_k(X)`-many factors — for $10^{300}$, that's 69 witnesses: **actually feasible** as a per-witness theorem (each witness $n \le 4372$ is small!). This is a nice small win: the $k=2$ sweep's 69 bad starts can be formalized as 69 `decide`-able statements.

## C.5 Honest bottom line

The lab's current state (Rust engine + Python references + certified sweeps) is the right architecture for *this* problem: the bottleneck is exact enumeration at scale, which Lean is bad at, and the combinatorial core (Lemma 1, CRT rules, small-$L$ counts) is exactly what Lean is good at. **Recommendation: P0–P4 (about 3–4 weeks of focused work) gives a formalized Lemma 1 + Theorem 1 + small-$L$ Theorem-5 analogue; the big exact constants stay computational.**