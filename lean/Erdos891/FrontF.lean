import Erdos891.Basic

/-!
# Erdős Problem #891 — Algebraic Core of Front F (Conditioning Modulus & Lemma 2)

Formalizes the unconditional arithmetic core of `FRONT_F_891.md` §2.1 & §4:
* `M_RP R P`: the conditioning modulus `∏_{r ≤ R prime} r^(Nat.log r P)`.
* `M_RP_dvd_lcm`: for all `P > 0`, `M_RP R P` divides `lcm(1, ..., P)`.
* `M_RP_le_pow_pi`: `M_RP R P ≤ P ^ #{r ≤ R : r prime}` (the exact integer form
  of `log M_{R,P} ≤ π(R) log P`).
* `residual_prime_gt_R`: for any `0 < h ≤ P`, every prime factor of the residual
  order `h' = h / gcd(h, M_RP R P)` is strictly greater than `R`.
* `lemma2_quot_one_or_prime`: if `0 < h ≤ P` and `P < R^2`, then the residual
  order `h' = h / gcd(h, M_RP R P)` is either **`1`** or a **single prime `r > R`**.
  (This is the exact mechanism eliminating all `r^e` with `e ≥ 2` and all `r₁ r₂`
  cross terms in Lemma 2 of `FRONT_F_891.md`.)

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Erdos891

/-- Finset of primes `r ≤ R`. -/
def primesUpTo (R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter Nat.Prime

/-- The Front F conditioning modulus `M_{R,P} = ∏_{r ≤ R prime} r^(⌊log_r P⌋)`. -/
def M_RP (R P : ℕ) : ℕ :=
  ∏ r ∈ primesUpTo R, r ^ Nat.log r P

/-- Every prime `r` satisfies `r^(Nat.log r P) ≤ P` when `P > 0`. -/
lemma prime_pow_log_le {r P : ℕ} (hP : 0 < P) :
    r ^ Nat.log r P ≤ P :=
  Nat.pow_log_le_self r (Nat.ne_of_gt hP)

/-- `M_{R,P}` is always positive. -/
lemma M_RP_pos (R P : ℕ) : 0 < M_RP R P := by
  unfold M_RP
  refine Finset.prod_pos (fun r hr => ?_)
  exact pow_pos (Finset.mem_filter.mp hr).2.pos _

/-- **Divisibility in the common period:** `M_{R,P} ∣ lcm(1, ..., P)` for all `P > 0`. -/
theorem M_RP_dvd_lcm (R P : ℕ) (hP : 0 < P) :
    M_RP R P ∣ (Finset.Icc 1 P).lcm id := by
  unfold M_RP
  have hprod : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) →
      (∏ r ∈ s, r ^ Nat.log r P) ∣ (Finset.Icc 1 P).lcm id := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert r s hr ih =>
      intro hs
      rw [Finset.prod_insert hr]
      have hrp : r.Prime := hs r (Finset.mem_insert_self r s)
      have hsr : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hdiv_r : r ^ Nat.log r P ∣ (Finset.Icc 1 P).lcm id :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos hrp.pos _, prime_pow_log_le hP⟩)
      have hdiv_s : (∏ q ∈ s, q ^ Nat.log q P) ∣ (Finset.Icc 1 P).lcm id := ih hsr
      have hcop : (r ^ Nat.log r P).Coprime (∏ q ∈ s, q ^ Nat.log q P) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hqp : q.Prime := hsr q hq
        have hne : r ≠ q := fun heq => hr (heq ▸ hq)
        exact ((Nat.coprime_primes hrp hqp).mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd hdiv_r hdiv_s
  exact hprod (primesUpTo R) (fun r hr => (Finset.mem_filter.mp hr).2)

/-- **Integer size bound:** `M_{R,P} ≤ P ^ π(R)` (exact form of `log M_{R,P} ≤ π(R) log P`). -/
theorem M_RP_le_pow_pi (R P : ℕ) (hP : 0 < P) :
    M_RP R P ≤ P ^ (primesUpTo R).card := by
  unfold M_RP
  calc
    ∏ r ∈ primesUpTo R, r ^ Nat.log r P
        ≤ ∏ _r ∈ primesUpTo R, P :=
          Finset.prod_le_prod' (fun r _ => prime_pow_log_le hP)
    _ = P ^ (primesUpTo R).card := by simp

/-- For any `0 < h ≤ P` and any prime `r ≤ R`, `r ^ multiplicity r h` divides `M_{R,P}`. -/
lemma prime_pow_val_dvd_M_RP {R P h r : ℕ} (hh_pos : 0 < h) (hh_le : h ≤ P)
    (hr_prime : r.Prime) (hr_le : r ≤ R) :
    r ^ multiplicity r h ∣ M_RP R P := by
  have hval_dvd_h : r ^ multiplicity r h ∣ h := pow_multiplicity_dvd r h
  have hval_le_P : r ^ multiplicity r h ≤ P :=
    le_trans (Nat.le_of_dvd hh_pos hval_dvd_h) hh_le
  have hlog : multiplicity r h ≤ Nat.log r P :=
    Nat.le_log_of_pow_le hr_prime.one_lt hval_le_P
  have hr_mem : r ∈ primesUpTo R :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_prime.pos, hr_le⟩, hr_prime⟩
  exact dvd_trans (Nat.pow_dvd_pow r hlog) (Finset.dvd_prod_of_mem _ hr_mem)

/-- Every prime factor of the residual order `h' = h / gcd(h, M_{R,P})` is strictly `> R`. -/
theorem residual_prime_gt_R {R P h p : ℕ} (hh_pos : 0 < h) (hh_le : h ≤ P)
    (hp_prime : p.Prime) (hp_dvd : p ∣ h / Nat.gcd h (M_RP R P)) :
    R < p := by
  by_contra hle
  push Not at hle
  have : Fact p.Prime := ⟨hp_prime⟩
  set g := Nat.gcd h (M_RP R P)
  set q := h / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hh_pos
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h (M_RP R P)
  have hmul : g * q = h := Nat.mul_div_cancel' hg_dvd_h
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  -- Since `p ^ multiplicity p h` divides both `h` and `M_{R,P}`, it divides `g`.
  have hpv_dvd_h : p ^ multiplicity p h ∣ h := pow_multiplicity_dvd p h
  have hpv_dvd_M : p ^ multiplicity p h ∣ M_RP R P :=
    prime_pow_val_dvd_M_RP hh_pos hh_le hp_prime hle
  have hpv_dvd_g : p ^ multiplicity p h ∣ g := Nat.dvd_gcd hpv_dvd_h hpv_dvd_M
  have hval_le : multiplicity p h ≤ multiplicity p g :=
    (multiplicity_dvd_iff_le (Nat.ne_of_gt hg_pos)).mp hpv_dvd_g
  have hval_q_pos : 1 ≤ multiplicity p q :=
    one_le_multiplicity_of_dvd (Nat.ne_of_gt hq_pos) hp_dvd
  have hval_mul : multiplicity p h = multiplicity p g + multiplicity p q := by
    rw [← hmul, Nat.multiplicity_mul (Nat.ne_of_gt hg_pos) (Nat.ne_of_gt hq_pos)]
  omega

/-- **Lemma 2 (algebraic core, unconditional — `FRONT_F_891.md` §4).**
For any `0 < h ≤ P` and `P < R^2`, the residual order `h' = h / gcd(h, M_{R,P})`
is either `1` or a single prime `r > R`. -/
theorem lemma2_quot_one_or_prime {R P h : ℕ} (hh_pos : 0 < h) (hh_le : h ≤ P)
    (hPR : P < R ^ 2) :
    let h' := h / Nat.gcd h (M_RP R P)
    h' = 1 ∨ (h'.Prime ∧ R < h') := by
  intro h'
  have hg_dvd : Nat.gcd h (M_RP R P) ∣ h := Nat.gcd_dvd_left _ _
  have hh'_le_P : h' ≤ P := le_trans (Nat.div_le_self h _) hh_le
  have hmul : Nat.gcd h (M_RP R P) * h' = h := Nat.mul_div_cancel' hg_dvd
  have hh'_pos : 0 < h' := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  by_cases h1 : h' = 1
  · exact Or.inl h1
  · right
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd h1
    have hp_gt : R < p := residual_prime_gt_R hh_pos hh_le hp_prime hp_dvd
    obtain ⟨k, hk⟩ := hp_dvd
    have hk_eq_1 : k = 1 := by
      by_contra hk_ne
      have hk_pos : 0 < k := by
        refine Nat.pos_of_ne_zero ?_
        intro h0
        rw [h0, mul_zero] at hk
        omega
      obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd hk_ne
      have hq_dvd_h' : q ∣ h' := dvd_trans hq_dvd_k (hk ▸ dvd_mul_left k p)
      have hq_gt : R < q := residual_prime_gt_R hh_pos hh_le hq_prime hq_dvd_h'
      have hq_le_k : q ≤ k := Nat.le_of_dvd hk_pos hq_dvd_k
      have hR2_le : R ^ 2 < h' := by
        calc R ^ 2 = R * R := by ring
          _ < p * q := Nat.mul_lt_mul_of_lt_of_lt hp_gt hq_gt
          _ ≤ p * k := Nat.mul_le_mul_left p hq_le_k
          _ = h' := hk.symm
      omega
    have heq : h' = p := by rw [hk, hk_eq_1, mul_one]
    exact ⟨heq ▸ hp_prime, heq ▸ hp_gt⟩

end Erdos891
