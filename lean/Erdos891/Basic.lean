import Mathlib

/-!
# Erdős Problem #891 — Combinatorial Core (Lemma 1 & Offset/Square Lemmas)

This module formalizes the exact, unconditional combinatorial core of
`PROOF.md` using standard `mathlib` definitions (`Nat.Prime`, `Nat.primeFactors`,
`Finset.Ico`, `Finset.Icc`).

Main results (no `sorry`, no custom axioms, no `native_decide`):
* `Erdos891.existsUnique_multiple_in_Ico`: every interval `[n, n + P)` (`P > 0`)
  contains a unique multiple of `P`.
* `Erdos891.lemma1_smooth_centre`: every bad interval `[n, n + P)` (where
  `P = ∏ p ∈ S, p`, `S` a finset of `k` primes, `n ≥ 1`) contains a unique
  multiple `c` of `P`, and this centre satisfies `c.primeFactors = S` and
  `omega c = k` (i.e. `c` is strictly `S`-smooth with every exponent `≥ 1`).
* `Erdos891.lemma1_card_bound`: counting consequence
  `B_k(X) ≤ P * #{c ∈ [P, X + P) : c.primeFactors = S}`.
* `Erdos891.window_contains_offset`: for every `p ∈ S` and `s = P / p`, every
  interval `[n, n + P)` containing `c ≥ P` contains either `c - s` or `c + s`.
* `Erdos891.r2_kill_minus_offset`: the `r = 2` square-factorization kill rule
  used in Theorems 2–5 (`c = s * u^2`, `P ∣ u` ⇒ `omega (c - s) ≥ k + 1`).
-/

namespace Erdos891

/-- Number of distinct prime factors of `n`, using `mathlib`'s `Nat.primeFactors`. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- `n` is a bad start for parameters `(k, P)` if every `x ∈ [n, n + P)` has `ω(x) ≤ k`. -/
def isBadStart (k P n : ℕ) : Prop :=
  ∀ x ∈ Finset.Ico n (n + P), omega x ≤ k

instance (k P n : ℕ) : Decidable (isBadStart k P n) := by
  unfold isBadStart
  infer_instance

/-- Every `P` consecutive natural numbers (`P > 0`) contain a unique multiple of `P`. -/
theorem existsUnique_multiple_in_Ico {P : ℕ} (hP : 0 < P) (n : ℕ) :
    ∃! c, c ∈ Finset.Ico n (n + P) ∧ P ∣ c := by
  let r := n % P
  let c := if r = 0 then n else n + (P - r)
  have hr_lt : r < P := Nat.mod_lt n hP
  have hc_mem : c ∈ Finset.Ico n (n + P) := by
    rw [Finset.mem_Ico]
    by_cases h0 : r = 0
    · simp only [c, h0, ↓reduceIte]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right hP⟩
    · simp only [c, h0, ↓reduceIte]
      have : 0 < r := Nat.pos_of_ne_zero h0
      omega
  have hc_dvd : P ∣ c := by
    have hdiv := Nat.div_add_mod n P
    by_cases h0 : r = 0
    · simp only [c, h0, ↓reduceIte]
      exact ⟨n / P, by omega⟩
    · simp only [c, h0, ↓reduceIte]
      refine ⟨n / P + 1, ?_⟩
      have hr_le : r ≤ P := le_of_lt hr_lt
      calc
        n + (P - r) = (P * (n / P) + r) + (P - r) := by rw [hdiv]
        _ = P * (n / P) + (r + (P - r)) := by omega
        _ = P * (n / P) + P := by rw [Nat.add_sub_of_le hr_le]
        _ = P * (n / P + 1) := by ring
  refine ⟨c, ⟨hc_mem, hc_dvd⟩, ?_⟩
  rintro d ⟨hd_mem, hd_dvd⟩
  rw [Finset.mem_Ico] at hd_mem hc_mem
  obtain ⟨a, ha⟩ := hc_dvd
  obtain ⟨b, hb⟩ := hd_dvd
  have h1 : P * b < P * (a + 1) := by
    calc P * b = d := hb.symm
      _ < n + P := hd_mem.2
      _ ≤ c + P := by omega
      _ = P * a + P := by rw [ha]
      _ = P * (a + 1) := by ring
  have h2 : P * a < P * (b + 1) := by
    calc P * a = c := ha.symm
      _ < n + P := hc_mem.2
      _ ≤ d + P := by omega
      _ = P * b + P := by rw [hb]
      _ = P * (b + 1) := by ring
  have hba : b < a + 1 := Nat.lt_of_mul_lt_mul_left h1
  have hab : a < b + 1 := Nat.lt_of_mul_lt_mul_left h2
  have hEq : b = a := by omega
  rw [hb, ha, hEq]

/-- Product of a finset of primes is positive. -/
lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos (fun p hp => (hS p hp).pos)

/-- Every prime in `S` divides the prime factors of any nonzero multiple of `∏ p ∈ S, p`. -/
lemma subset_primeFactors_of_prod_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {c : ℕ} (hc : c ≠ 0) (hdvd : (∏ p ∈ S, p) ∣ c) : S ⊆ c.primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors]
  refine ⟨hS p hp, ?_, hc⟩
  exact dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd

/-- **Lemma 1 (Exact Smooth-Centre Reduction, general `k`).**
For any finset `S` of `k` primes with `P = ∏ p ∈ S, p` and any bad start `n ≥ 1`,
there exists a unique multiple `c` of `P` in `[n, n + P)`, and it necessarily satisfies
`c ≠ 0`, `c.primeFactors = S` (every prime factor of `c` lies in `S` and every `p ∈ S`
divides `c`), and `omega c = k`. -/
theorem lemma1_smooth_centre {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 1 ≤ n) (hbad : isBadStart S.card (∏ p ∈ S, p) n) :
    ∃! c, c ∈ Finset.Ico n (n + ∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ∣ c ∧
      c ≠ 0 ∧ c.primeFactors = S ∧ omega c = S.card := by
  set P := ∏ p ∈ S, p
  have hP : 0 < P := prod_primes_pos hS
  obtain ⟨c, ⟨hc_mem, hc_dvd⟩, huniq⟩ := existsUnique_multiple_in_Ico hP n
  have hc_ge_n : n ≤ c := (Finset.mem_Ico.mp hc_mem).1
  have hc_ne : c ≠ 0 := by omega
  have hsub : S ⊆ c.primeFactors := subset_primeFactors_of_prod_dvd hS hc_ne hc_dvd
  have hcard_le : c.primeFactors.card ≤ S.card := hbad c hc_mem
  have heq : c.primeFactors = S :=
    (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have homega : omega c = S.card := by
    simp [omega, heq]
  refine ⟨c, ⟨hc_mem, hc_dvd, hc_ne, heq, homega⟩, ?_⟩
  rintro d ⟨hd_mem, hd_dvd, _, _, _⟩
  exact huniq d ⟨hd_mem, hd_dvd⟩

/-- **Lemma 1 (Counting Bound, general `k`).**
Every smooth centre `c` belongs to at most `P` intervals `[n, n + P)`, so
`B_k(X) ≤ P * #{c ∈ [P, X + P) : c.primeFactors = S}`. -/
theorem lemma1_card_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    let P := ∏ p ∈ S, p
    ((Finset.Icc 1 X).filter (isBadStart S.card P)).card ≤
      P * ((Finset.Ico P (X + P)).filter (fun c => c.primeFactors = S)).card := by
  intro P
  have hP : 0 < P := prod_primes_pos hS
  let bads := (Finset.Icc 1 X).filter (isBadStart S.card P)
  let centres := (Finset.Ico P (X + P)).filter (fun c => c.primeFactors = S)
  -- Cover `bads` by the union of intervals `[c - (P - 1), c]` for each smooth centre `c`.
  have hcover : bads ⊆ centres.biUnion (fun c => Finset.Ico (c + 1 - P) (c + 1)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hbad⟩ := hn
    obtain ⟨c, ⟨hc_mem, hc_dvd, hc_ne, hc_pf, _⟩, _⟩ := lemma1_smooth_centre hS hn1 hbad
    rw [Finset.mem_Ico] at hc_mem
    have hc_ge_P : P ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc_ne) hc_dvd
    rw [Finset.mem_biUnion]
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hc_ge_P, by omega⟩, hc_pf⟩
    · rw [Finset.mem_Ico]
      omega
  calc
    bads.card
        ≤ (centres.biUnion (fun c => Finset.Ico (c + 1 - P) (c + 1))).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ c ∈ centres, (Finset.Ico (c + 1 - P) (c + 1)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ centres, P := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          rw [Nat.card_Ico]
          omega
    _ = P * centres.card := by
          simp [mul_comm]

/-- **Window-offset lemma (used in Theorem 1 & Theorems 2–5).**
If `c ∈ [n, n + P)` with `P = ∏ p ∈ S, p`, `p ∈ S`, `s = P / p`, and `s ≤ c`,
then at least one of `c - s` or `c + s` lies in `[n, n + P)`. -/
theorem window_contains_offset {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p n c : ℕ} (hp : p ∈ S) (hc_mem : c ∈ Finset.Ico n (n + ∏ q ∈ S, q))
    (_hs_le : (∏ q ∈ S, q) / p ≤ c) :
    let s := (∏ q ∈ S, q) / p
    c - s ∈ Finset.Ico n (n + ∏ q ∈ S, q) ∨ c + s ∈ Finset.Ico n (n + ∏ q ∈ S, q) := by
  intro s
  set P := ∏ q ∈ S, q
  have hp_prime : p.Prime := hS p hp
  have hp_dvd : p ∣ P := Finset.dvd_prod_of_mem _ hp
  have hs_mul : s * p = P := Nat.div_mul_cancel hp_dvd
  have h2s_le : 2 * s ≤ P := by
    calc 2 * s ≤ p * s := Nat.mul_le_mul_right s hp_prime.two_le
      _ = s * p := by ring
      _ = P := hs_mul
  rw [Finset.mem_Ico] at hc_mem
  by_cases h : n + s ≤ c
  · left
    rw [Finset.mem_Ico]
    omega
  · right
    rw [Finset.mem_Ico]
    omega

/-- **Square-factorization (`r = 2`) kill rule.**
Let `S` be a finset of primes containing `2` and `p`, let `P = ∏ q ∈ S, q`, `s = P / p`,
and suppose `c = s * u^2` with `P ∣ u` and `3 ≤ u` (automatic whenever `S.card ≥ 2`,
since then `u ≥ P ≥ 6`). Then `c - s = s * (u - 1) * (u + 1)` has strictly more than
`S.card` distinct prime factors: `omega (c - s) ≥ S.card + 1`. -/
theorem r2_kill_minus_offset {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p u : ℕ} (h2 : 2 ∈ S) (hp : p ∈ S)
    (hu_dvd : (∏ q ∈ S, q) ∣ u) (hu_ge : 3 ≤ u) :
    let P := ∏ q ∈ S, q
    let s := P / p
    S.card + 1 ≤ omega (s * u ^ 2 - s) := by
  intro P s
  have hp_dvd : p ∣ P := Finset.dvd_prod_of_mem _ hp
  have hs_mul : s * p = P := Nat.div_mul_cancel hp_dvd
  have hs_eq_erase : s = ∏ q ∈ S.erase p, q := by
    have hprod : p * ∏ q ∈ S.erase p, q = P := Finset.mul_prod_erase S id hp
    have hp_pos : 0 < p := (hS p hp).pos
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
  have hs_pos : 0 < s := by
    rw [hs_eq_erase]
    exact prod_primes_pos (fun q hq => hS q (Finset.mem_of_mem_erase hq))
  -- Factor `s * u^2 - s = s * (u - 1) * (u + 1)`.
  have hfact : s * u ^ 2 - s = s * (u - 1) * (u + 1) := by
    have h1 : (u - 1) * (u + 1) + 1 = u ^ 2 := by
      zify [show 1 ≤ u by omega]
      ring
    have h2' : s * (u - 1) * (u + 1) + s = s * u ^ 2 := by
      calc s * (u - 1) * (u + 1) + s
          = s * ((u - 1) * (u + 1) + 1) := by ring
        _ = s * u ^ 2 := by rw [h1]
    omega
  rw [hfact]
  -- Pick primes `q₁ ∣ u - 1` and `q₂ ∣ u + 1`.
  obtain ⟨q₁, hq₁_prime, hq₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : u - 1 ≠ 1)
  obtain ⟨q₂, hq₂_prime, hq₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : u + 1 ≠ 1)
  -- Neither `q₁` nor `q₂` belongs to `S`, because every `q ∈ S` divides `u`.
  have hq₁_not_mem : q₁ ∉ S := by
    intro hq₁_in
    have hd_u : q₁ ∣ u := dvd_trans (Finset.dvd_prod_of_mem _ hq₁_in) hu_dvd
    have hd_one : q₁ ∣ 1 := by
      have hsub : u - (u - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hd_u hq₁_dvd
    exact hq₁_prime.not_dvd_one hd_one
  have hq₂_not_mem : q₂ ∉ S := by
    intro hq₂_in
    have hd_u : q₂ ∣ u := dvd_trans (Finset.dvd_prod_of_mem _ hq₂_in) hu_dvd
    have hd_one : q₂ ∣ 1 := by
      have hsub : u + 1 - u = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hq₂_dvd hd_u
    exact hq₂_prime.not_dvd_one hd_one
  -- `q₁ ≠ q₂`, because `2 ∣ u` makes `u - 1` and `u + 1` odd, while `q₁, q₂ ∣ (u + 1) - (u - 1) = 2`.
  have hq₁_ne_q₂ : q₁ ≠ q₂ := by
    intro heq
    subst heq
    have hd_2 : q₁ ∣ 2 := by
      have hsub : (u + 1) - (u - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hq₂_dvd hq₁_dvd
    have hq₁_eq_2 : q₁ = 2 := (Nat.prime_dvd_prime_iff_eq hq₁_prime Nat.prime_two).mp hd_2
    exact hq₁_not_mem (hq₁_eq_2 ▸ h2)
  -- Show `(S.erase p) ∪ {q₁, q₂} ⊆ (s * (u - 1) * (u + 1)).primeFactors`.
  have hprod_ne : s * (u - 1) * (u + 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (Nat.ne_of_gt hs_pos) (by omega)) (by omega)
  let T := insert q₁ (insert q₂ (S.erase p))
  have hT_sub : T ⊆ (s * (u - 1) * (u + 1)).primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors]
    simp only [T, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hq_erase
    · exact ⟨hq₁_prime, dvd_trans hq₁_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), hprod_ne⟩
    · exact ⟨hq₂_prime, dvd_trans hq₂_dvd (dvd_mul_left _ _), hprod_ne⟩
    · refine ⟨hS q (Finset.mem_of_mem_erase hq_erase), ?_, hprod_ne⟩
      have hqs : q ∣ s := by
        rw [hs_eq_erase]
        exact Finset.dvd_prod_of_mem _ hq_erase
      exact dvd_trans hqs (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hq₂_not_erase : q₂ ∉ S.erase p := fun h => hq₂_not_mem (Finset.mem_of_mem_erase h)
  have hq₁_not_ins : q₁ ∉ insert q₂ (S.erase p) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hq₁_ne_q₂, fun h => hq₁_not_mem (Finset.mem_of_mem_erase h)⟩
  have hT_card : T.card = S.card + 1 := by
    have hcard_erase : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [show T = insert q₁ (insert q₂ (S.erase p)) from rfl,
      Finset.card_insert_of_notMem hq₁_not_ins,
      Finset.card_insert_of_notMem hq₂_not_erase,
      hcard_erase]
    omega
  calc
    S.card + 1 = T.card := hT_card.symm
    _ ≤ (s * (u - 1) * (u + 1)).primeFactors.card := Finset.card_le_card hT_sub

end Erdos891
