import Erdos891.Basic

/-!
# Erdős Problem #891 — CRT kill rule

This module formalizes the elementary engine behind the CRT kills used in
Theorems 2–5 of `PROOF.md`:

* `sharedPrimes S t` is the set of primes `p ∈ S` dividing the window offset
  `t`; if the centre `c` is a multiple of `P = ∏ p ∈ S, p`, every such `p`
  automatically divides `c + t`.
* `crt_kill_rule`: if `Q` is a finset of primes outside `S`, all dividing
  `c + t`, and `|sharedPrimes S t| + |Q| ≥ |S| + 1`, then
  `ω(c + t) ≥ |S| + 1` (so `c + t` cannot lie in a bad window of parameter
  `|S|`).
* `crt_rule_with_distinguished_prime`: the explicit form with one
  distinguished extra prime `q ∉ S` dividing `c + t` "together with enough
  distinct primes".

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Erdos891

/-- Primes in `S` dividing the offset `t`.  If `P = ∏ p ∈ S, p` divides the
centre `c`, these are exactly the primes of `S` that certainly divide `c + t`. -/
def sharedPrimes (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  S.filter (fun p => p ∣ t)

lemma sharedPrimes_subset (S : Finset ℕ) (t : ℕ) : sharedPrimes S t ⊆ S :=
  Finset.filter_subset _ _

lemma card_sharedPrimes_eq_filter (S : Finset ℕ) (t : ℕ) :
    (sharedPrimes S t).card = (S.filter (fun p => p ∣ t)).card := rfl

/-- Every prime in a finset `T` dividing a nonzero `n` contributes to `ω n`. -/
lemma omega_ge_card_of_primes_dvd {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ n) : T.card ≤ omega n := by
  apply Finset.card_le_card
  intro p hp
  rw [Nat.mem_primeFactors]
  exact ⟨(hT p hp).1, (hT p hp).2, hn⟩

/-- **General CRT kill rule.**  Let `S` be a finset of primes with `k = |S|`,
`P = ∏ p ∈ S, p`, and suppose `P ∣ c`.  Let `Q` be a finset of primes outside
`S`, all dividing `c + t`.  Then the primes of `S` dividing `t` (which also
divide `c + t`) together with `Q` are distinct prime divisors of `c + t`:

`|sharedPrimes S t| + |Q| ≤ ω(c + t)`.

In particular, if the count is `≥ k + 1`, then `ω(c + t) ≥ k + 1`. -/
theorem crt_kill_rule {S Q : Finset ℕ} {c t k : ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (_hScard : S.card = k)
    (hPc : (∏ p ∈ S, p) ∣ c)
    (hpos : 0 < c + t)
    (hQprime : ∀ q ∈ Q, q.Prime)
    (hQnotS : ∀ q ∈ Q, q ∉ S)
    (hQdvd : ∀ q ∈ Q, q ∣ c + t)
    (hcnt : (sharedPrimes S t).card + Q.card ≥ k + 1) :
    k + 1 ≤ omega (c + t) := by
  have hne : c + t ≠ 0 := Nat.ne_of_gt hpos
  have hsubset : sharedPrimes S t ∪ Q ⊆ (c + t).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors]
    refine ⟨?_, ?_, hne⟩
    · rcases Finset.mem_union.mp hp with hpD | hpQ
      · exact hSprime p ((Finset.mem_filter.mp hpD).1)
      · exact hQprime p hpQ
    · rcases Finset.mem_union.mp hp with hpD | hpQ
      · have hpmem : p ∈ S := (Finset.mem_filter.mp hpD).1
        have hpdivt : p ∣ t := (Finset.mem_filter.mp hpD).2
        have hpdivP : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem id hpmem
        have hpdivc : p ∣ c := dvd_trans hpdivP hPc
        exact dvd_add hpdivc hpdivt
      · exact hQdvd p hpQ
  have hdisj : Disjoint (sharedPrimes S t) Q := by
    rw [Finset.disjoint_left]
    intro p hpD hpQ
    exact hQnotS p hpQ (Finset.mem_filter.mp hpD).1
  have hcard_union : (sharedPrimes S t ∪ Q).card =
      (sharedPrimes S t).card + Q.card := Finset.card_union_of_disjoint hdisj
  have hcard_le : (sharedPrimes S t ∪ Q).card ≤ omega (c + t) := by
    simpa [omega] using Finset.card_le_card hsubset
  calc
    k + 1 ≤ (sharedPrimes S t).card + Q.card := hcnt
    _ = (sharedPrimes S t ∪ Q).card := hcard_union.symm
    _ ≤ omega (c + t) := hcard_le

/-- **CRT kill rule with a distinguished prime `q ∉ S`.**  If `q` is prime,
`q ∉ S`, `q ∣ c + t`, and `R` is a finset of further distinct primes outside
`S` (and not equal to `q`) dividing `c + t`, then
`|sharedPrimes S t| + |R| + 1 ≤ ω(c + t)`.  Hence if this count is at least
`|S| + 1`, then `ω(c + t) ≥ |S| + 1`. -/
theorem crt_rule_with_distinguished_prime {S R : Finset ℕ} {q c t k : ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hScard : S.card = k)
    (hPc : (∏ p ∈ S, p) ∣ c)
    (hpos : 0 < c + t)
    (hqprime : q.Prime) (hqnotS : q ∉ S) (hqdvd : q ∣ c + t)
    (hRprime : ∀ r ∈ R, r.Prime) (hRnotS : ∀ r ∈ R, r ∉ S)
    (hRnotq : q ∉ R) (hRdvd : ∀ r ∈ R, r ∣ c + t)
    (hcnt : (sharedPrimes S t).card + R.card + 1 ≥ k + 1) :
    k + 1 ≤ omega (c + t) := by
  let Q : Finset ℕ := insert q R
  have hQprime : ∀ r ∈ Q, r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact hqprime
    · exact hRprime r hrR
  have hQnotS : ∀ r ∈ Q, r ∉ S := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact hqnotS
    · exact hRnotS r hrR
  have hQdvd : ∀ r ∈ Q, r ∣ c + t := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact hqdvd
    · exact hRdvd r hrR
  have hQcard : Q.card = R.card + 1 := by
    rw [Finset.card_insert_of_notMem hRnotq]
  have hcnt' : (sharedPrimes S t).card + Q.card ≥ k + 1 := by
    rw [hQcard]
    omega
  exact crt_kill_rule hSprime hScard hPc hpos hQprime hQnotS hQdvd hcnt'

/-- Concrete corollary for the `k = 5` rule of Theorem 5: four primes of `S`
divide `t` and two extra primes outside `S` divide `c + t` imply
`ω(c + t) ≥ 6`. -/
theorem omega_ge_six_of_four_shared_two_extra {S Q : Finset ℕ} {c t : ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hScard : S.card = 5)
    (hPc : (∏ p ∈ S, p) ∣ c) (hpos : 0 < c + t)
    (hQprime : ∀ q ∈ Q, q.Prime) (hQnotS : ∀ q ∈ Q, q ∉ S)
    (hQdvd : ∀ q ∈ Q, q ∣ c + t)
    (hshared : 4 ≤ (sharedPrimes S t).card) (hQcard : 2 ≤ Q.card) :
    6 ≤ omega (c + t) := by
  have h := crt_kill_rule hSprime hScard hPc hpos hQprime hQnotS hQdvd (by omega : (sharedPrimes S t).card + Q.card ≥ 5 + 1)
  exact h

end Erdos891
