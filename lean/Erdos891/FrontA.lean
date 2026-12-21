import Erdos891.Basic

/-!
# Erdős Problem #891 — Front A Reductions (Lemma A1 & Corollary A1b)

Formalizes the unconditional `k = 2` (`P = 6`, `S = {2, 3}`) reduction from
`FRONT_A_891.md` (audit-corrected version):

* `Erdos891.lemma_A1`: `B2 X ≤ D X + 5 * M (X + 5)` for all `X : ℕ`.
* `Erdos891.cor_A1b_D`: `D X ≤ Mplus1 X` for all `X : ℕ`.
* `Erdos891.cor_A1b`: `B2 X ≤ Mplus1 X + 5 * M (X + 5)` for all `X : ℕ`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Erdos891

/-- `S₂ = {2, 3}`, whose product is `P₂ = 6`. -/
def S2 : Finset ℕ := {2, 3}

lemma S2_prime : ∀ p ∈ S2, p.Prime := by
  intro p hp
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num

lemma S2_card : S2.card = 2 := by decide

lemma S2_prod : ∏ p ∈ S2, p = 6 := by decide

/-- `c` is a `3`-smooth centre (`c = 2^a 3^b` with `a, b ≥ 1`). -/
def isSmoothCentre (c : ℕ) : Prop :=
  0 < c ∧ c.primeFactors = S2

instance (c : ℕ) : Decidable (isSmoothCentre c) := by
  unfold isSmoothCentre
  infer_instance

/-- `B₂(X)`: number of bad starts `n ∈ [1, X]` for `k = 2`, `P₂ = 6`. -/
def B2 (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (isBadStart 2 6)).card

/-- `M(Y)`: number of `3`-smooth centres `c ∈ [1, Y]` with `ω(c - 1) ≤ 2`. -/
def M (Y : ℕ) : ℕ :=
  ((Finset.Icc 1 Y).filter (fun c => isSmoothCentre c ∧ omega (c - 1) ≤ 2)).card

/-- `M₊₁(Y)`: number of `3`-smooth centres `c ∈ [1, Y]` with `ω(c + 1) ≤ 2`. -/
def Mplus1 (Y : ℕ) : ℕ :=
  ((Finset.Icc 1 Y).filter (fun c => isSmoothCentre c ∧ omega (c + 1) ≤ 2)).card

/-- `D(X)`: number of diagonal bad starts (`c ∈ [1, X]` smooth centre with `[c, c + 6)` bad). -/
def D (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun c => isSmoothCentre c ∧ isBadStart 2 6 c)).card

/-- **Lemma A1 (unconditional).** For every `X : ℕ`,
`B₂(X) ≤ D(X) + 5 * M(X + 5)`. -/
theorem lemma_A1 (X : ℕ) : B2 X ≤ D X + 5 * M (X + 5) := by
  let bads := (Finset.Icc 1 X).filter (isBadStart 2 6)
  let diags := (Finset.Icc 1 X).filter (fun c => isSmoothCentre c ∧ isBadStart 2 6 c)
  let mset := (Finset.Icc 1 (X + 5)).filter (fun c => isSmoothCentre c ∧ omega (c - 1) ≤ 2)
  have hcover : bads ⊆ diags ∪ mset.biUnion (fun c => Finset.Ico (c - 5) c) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hbad⟩ := hn
    have hbad' : isBadStart S2.card (∏ p ∈ S2, p) n := by
      simpa [S2_card, S2_prod] using hbad
    obtain ⟨c, ⟨hc_mem, hc_dvd, hc_ne, hc_pf, _⟩, _⟩ := lemma1_smooth_centre S2_prime hn1 hbad'
    rw [S2_prod] at hc_mem hc_dvd
    rw [Finset.mem_Ico] at hc_mem
    have hc_smooth : isSmoothCentre c := ⟨Nat.pos_of_ne_zero hc_ne, hc_pf⟩
    have hc_ge_6 : 6 ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc_ne) hc_dvd
    rw [Finset.mem_union]
    by_cases hnc : n = c
    · left
      subst hnc
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hc_smooth, hbad⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨c, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, hc_smooth, ?_⟩
        apply hbad (c - 1)
        rw [Finset.mem_Ico]
        omega
      · rw [Finset.mem_Ico]
        omega
  calc
    B2 X = bads.card := rfl
    _ ≤ (diags ∪ mset.biUnion (fun c => Finset.Ico (c - 5) c)).card :=
        Finset.card_le_card hcover
    _ ≤ diags.card + (mset.biUnion (fun c => Finset.Ico (c - 5) c)).card :=
        Finset.card_union_le _ _
    _ ≤ diags.card + ∑ c ∈ mset, (Finset.Ico (c - 5) c).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ diags.card + ∑ _c ∈ mset, 5 := by
        refine Nat.add_le_add_left (Finset.sum_le_sum (fun c _ => ?_)) _
        rw [Nat.card_Ico]
        omega
    _ = D X + 5 * M (X + 5) := by
        simp [D, M, diags, mset, mul_comm]

/-- **Corollary A1b (part 1, unconditional).** Every diagonal bad start `c` has
`c + 1 ∈ [c, c + 6)`, so `ω(c + 1) ≤ 2`; hence `D(X) ≤ M₊₁(X)`. -/
theorem cor_A1b_D (X : ℕ) : D X ≤ Mplus1 X := by
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨hc.1, hc.2.1, ?_⟩
  apply hc.2.2 (c + 1)
  rw [Finset.mem_Ico]
  omega

/-- **Corollary A1b (unconditional, audit-corrected).** For every `X : ℕ`,
`B₂(X) ≤ M₊₁(X) + 5 * M(X + 5)`. -/
theorem cor_A1b (X : ℕ) : B2 X ≤ Mplus1 X + 5 * M (X + 5) :=
  le_trans (lemma_A1 X) (Nat.add_le_add_right (cor_A1b_D X) _)

end Erdos891
