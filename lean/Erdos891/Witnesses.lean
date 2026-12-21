import Erdos891.Basic

/-!
# Erdős Problem #891 — Verified Witnesses & Axiom-Free Finite Facts

Small helper lemmas for computing `omega n` cleanly without `native_decide`,
plus direct Lean certificates for:
* The **455-fact** (`FRONT_A_891.md` §5.1): `455 = 5 · 7 · 13` has `omega 455 = 3`,
  and every `m ≡ 5 (mod 6)` with `5 ≤ m < 455` has `omega m ≤ 2`.
* The final certified bad start for **`k = 2`**: `n = 4372` (`c = 4374`) is a bad
  start (`omega x ≤ 2` on `[4372, 4378)`), while `n = 4373` is *not* (`omega 4378 = 3`).
* The final certified bad start for **`k = 3`**: `omega 8645 = 4` (witnessing that
  `8616` fails, right after `8615`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Erdos891

lemma omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  simp [omega, hp.primeFactors]

lemma omega_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : omega (p ^ a) = 1 := by
  simp [omega, Nat.primeFactors_prime_pow ha hp]

lemma omega_mul_le (a b : ℕ) : omega (a * b) ≤ omega a + omega b := by
  unfold omega
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.card_union_le _ _

lemma omega_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : omega (p * q) ≤ 2 := by
  calc omega (p * q) ≤ omega p + omega q := omega_mul_le p q
    _ = 1 + 1 := by rw [omega_prime hp, omega_prime hq]

lemma omega_pow_mul_pow_le {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) : omega (p ^ a * q ^ b) ≤ 2 := by
  calc omega (p ^ a * q ^ b) ≤ omega (p ^ a) + omega (q ^ b) := omega_mul_le _ _
    _ = 1 + 1 := by rw [omega_prime_pow hp ha, omega_prime_pow hq hb]

lemma omega_ge_of_primes_dvd {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : S.card ≤ omega n := by
  apply Finset.card_le_card
  intro p hp
  rw [Nat.mem_primeFactors]
  exact ⟨(hS p hp).1, (hS p hp).2, hn⟩

/-- **The 455-fact (`FRONT_A_891.md` §5.1):** `omega 455 = 3` (`455 = 5 · 7 · 13`). -/
theorem omega_455 : omega 455 = 3 := by
  have hge : 3 ≤ omega 455 := by
    have hcard : ({5, 7, 13} : Finset ℕ).card = 3 := by decide
    rw [← hcard]
    refine omega_ge_of_primes_dvd (by norm_num) ?_
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hle : omega 455 ≤ 3 := by
    have h : 455 = 5 * (7 * 13) := by norm_num
    rw [h]
    calc omega (5 * (7 * 13))
        ≤ omega 5 + omega (7 * 13) := omega_mul_le _ _
      _ ≤ 1 + 2 := Nat.add_le_add (le_of_eq (omega_prime (by norm_num)))
            (omega_two_primes (by norm_num) (by norm_num))
  omega

/-- Every `m ≡ 5 (mod 6)` with `5 ≤ m < 455` has `omega m ≤ 2`. -/
theorem fact_455_below : ∀ m : ℕ, 5 ≤ m → m < 455 → m % 6 = 5 → omega m ≤ 2 := by
  intro m h5 hlt hmod
  by_contra hgt
  push Not at hgt
  have hm_pos : 0 < m := by omega
  have hcard : 3 ≤ m.primeFactors.card := hgt
  -- Extract 3 distinct prime factors of `m`; none can be 2 or 3 since `m % 6 = 5`.
  have h_not_2 : 2 ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]; rintro ⟨_, hd, _⟩; omega
  have h_not_3 : 3 ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]; rintro ⟨_, hd, _⟩; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = 3 := by simp [L, Finset.length_sort, hS_card]
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hL_eq : ∃ a b c, L = [a, b, c] := by
    match L, hL_len with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  obtain ⟨p, q, r, hL_abc⟩ := hL_eq
  have hpq_lt : p < q := by
    rw [hL_abc] at hL_sorted; exact (List.pairwise_cons.mp hL_sorted).1 q (by simp)
  have hpr_lt : p < r := by
    rw [hL_abc] at hL_sorted; exact (List.pairwise_cons.mp hL_sorted).1 r (by simp)
  have hqr_lt : q < r := by
    rw [hL_abc] at hL_sorted
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).1 r (by simp)
  have mem_pf : ∀ t, t ∈ L → t ∈ m.primeFactors := fun t ht =>
    hS_sub ((Finset.mem_sort (· ≤ ·)).mp ht)
  have hp_mem : p ∈ m.primeFactors := mem_pf p (by simp [hL_abc])
  have hq_mem : q ∈ m.primeFactors := mem_pf q (by simp [hL_abc])
  have hr_mem : r ∈ m.primeFactors := mem_pf r (by simp [hL_abc])
  have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hr_pr : r.Prime := (Nat.mem_primeFactors.mp hr_mem).1
  have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hq_dvd : q ∣ m := (Nat.mem_primeFactors.mp hq_mem).2.1
  have hr_dvd : r ∣ m := (Nat.mem_primeFactors.mp hr_mem).2.1
  have prime_ge_5 : ∀ t, t.Prime → t ≠ 2 → t ≠ 3 → 5 ≤ t := by
    intro t ht h2 h3
    have := ht.two_le
    have h4 : t ≠ 4 := fun h => by subst h; norm_num at ht
    omega
  have hp5 : 5 ≤ p := prime_ge_5 p hp_pr (fun h => h_not_2 (h ▸ hp_mem)) (fun h => h_not_3 (h ▸ hp_mem))
  have hpqr_dvd : p * q * r ∣ m := by
    have h1 : p.Coprime q := (Nat.coprime_primes hp_pr hq_pr).mpr (Nat.ne_of_lt hpq_lt)
    have h2 : (p * q).Coprime r := Nat.Coprime.mul_left
      ((Nat.coprime_primes hp_pr hr_pr).mpr (Nat.ne_of_lt hpr_lt))
      ((Nat.coprime_primes hq_pr hr_pr).mpr (Nat.ne_of_lt hqr_lt))
    exact h2.mul_dvd_of_dvd_of_dvd (h1.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd) hr_dvd
  have hpqr_le : p * q * r ≤ m := Nat.le_of_dvd hm_pos hpqr_dvd
  -- Since `5 ≤ p < q < r` are primes and `p * q * r < 455`, we MUST have `(p, q, r) = (5, 7, 11)`.
  have next_prime_ge_5 : ∀ a b, a.Prime → b.Prime → a < b →
      (a = 5 → 7 ≤ b) ∧ (a = 7 → 11 ≤ b) ∧ (a = 11 → 13 ≤ b) := by
    intro a b _ hb hab
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have h6 : b ≠ 6 := fun h => by subst h; norm_num at hb
      omega
    · rintro rfl
      have h8 : b ≠ 8 := fun h => by subst h; norm_num at hb
      have h9 : b ≠ 9 := fun h => by subst h; norm_num at hb
      have h10 : b ≠ 10 := fun h => by subst h; norm_num at hb
      omega
    · rintro rfl
      have h12 : b ≠ 12 := fun h => by subst h; norm_num at hb
      omega
  have hp_eq : p = 5 := by
    by_contra hpne
    have hp6 : p ≠ 6 := fun h => by subst h; norm_num at hp_pr
    have hp7 : 7 ≤ p := by omega
    have hq8 : 8 ≤ q := by omega
    have hr9 : 9 ≤ r := by omega
    have : 7 * 8 * 9 ≤ p * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul hp7 hq8) hr9
    omega
  have hq7 : 7 ≤ q := (next_prime_ge_5 p q hp_pr hq_pr hpq_lt).1 hp_eq
  have hq_eq : q = 7 := by
    by_contra hqne
    have hq8 : q ≠ 8 := fun h => by subst h; norm_num at hq_pr
    have hq9 : q ≠ 9 := fun h => by subst h; norm_num at hq_pr
    have hq10 : q ≠ 10 := fun h => by subst h; norm_num at hq_pr
    have hq11 : 11 ≤ q := by omega
    have hr12 : 12 ≤ r := by omega
    have : 5 * 11 * 12 ≤ p * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq11) hr12
    omega
  have hr11 : 11 ≤ r := (next_prime_ge_5 q r hq_pr hr_pr hqr_lt).2.1 hq_eq
  have hr_eq : r = 11 := by
    by_contra hrne
    have hr12 : r ≠ 12 := fun h => by subst h; norm_num at hr_pr
    have hr13 : 13 ≤ r := by omega
    have : 5 * 7 * 13 ≤ p * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hr13
    omega
  -- Therefore `385 = 5 * 7 * 11 ∣ m < 455`, forcing `m = 385 ≡ 1 (mod 6)`, contradiction!
  have h385 : p * q * r = 385 := by simp [hp_eq, hq_eq, hr_eq]
  rw [h385] at hpqr_dvd
  obtain ⟨k, hk⟩ := hpqr_dvd
  have : k = 1 := by omega
  subst this
  omega

/-- Direct certificate: `4372` is a bad start for `k = 2, P₂ = 6`. -/
theorem bad_k2_4372 : isBadStart 2 6 4372 := by
  intro x hx
  have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  have hhi' : x < 4378 := by omega
  interval_cases x
  · rw [show (4372 : ℕ) = 2 ^ 2 * 1093 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact le_trans (le_of_eq (omega_prime (by norm_num))) (by norm_num)
  · rw [show (4374 : ℕ) = 2 ^ 1 * 3 ^ 7 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4375 : ℕ) = 5 ^ 4 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4376 : ℕ) = 2 ^ 3 * 547 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4377 : ℕ) = 3 ^ 1 * 1459 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Direct certificate: `4373` is NOT a bad start for `k = 2, P₂ = 6` (`4378 = 2 · 11 · 199`). -/
theorem not_bad_k2_4373 : ¬ isBadStart 2 6 4373 := by
  intro h
  have hle : omega 4378 ≤ 2 := h 4378 (by decide)
  have hge : 3 ≤ omega 4378 := by
    have hcard : ({2, 11, 199} : Finset ℕ).card = 3 := by decide
    rw [← hcard]
    refine omega_ge_of_primes_dvd (by norm_num) ?_
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  omega

/-- Direct certificate: `8615` is NOT beaten by `8616` (`8645 = 5 · 7 · 13 · 19`, `ω = 4`). -/
theorem omega_8645_ge_4 : 4 ≤ omega 8645 := by
  have hcard : ({5, 7, 13, 19} : Finset ℕ).card = 4 := by decide
  rw [← hcard]
  refine omega_ge_of_primes_dvd (by norm_num) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

/-- Direct certificate: `k = 7` killer `9699690 = 2·3·5·7·11·13·17·19` has `ω ≥ 8`. -/
theorem omega_9699690_ge_8 : 8 ≤ omega 9699690 := by
  have hcard : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ).card = 8 := by decide
  rw [← hcard]
  refine omega_ge_of_primes_dvd (by norm_num) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num⟩

end Erdos891
