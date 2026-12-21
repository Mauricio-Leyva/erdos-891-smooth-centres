import Erdos891.Witnesses

/-!
# Erdős Problem #891 — all 69 k=2 bad starts as explicit Lean witnesses

`badK2List` lists the 69 certified bad starts for `k = 2` (`P_2 = 6`),
all ≤ 4372 (completeness up to 4372 is certified computationally by the
sweeps; this file proves formally that every one of these 69 listed starts
is bad).  We prove:
* `badK2List_length : badK2List.length = 69`;
* `badK2List_all_bad : ∀ n ∈ badK2List, isBadStart 2 6 n`;
* `badK2List_last : badK2List.getLast? = some 4372`.

Each window lies inside one of 13 intervals `[a,b]` on which every integer
is shown to have `ω ≤ 2` by an explicit factorization into ≤ 2 prime powers.
Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace Erdos891

def badK2List : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 35, 36, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 71, 72, 91, 92, 93, 94, 95, 96, 141, 142, 143, 144, 157, 158, 159, 211, 212, 213, 214, 323, 324, 484, 862, 2302, 2303, 2304, 4372]

theorem badK2List_length : badK2List.length = 69 := by decide

theorem badK2List_last : badK2List.getLast? = some 4372 := by decide

theorem badK2List_nodup : badK2List.Nodup := by decide

/-- Every integer in [1, 29] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_1 : ∀ x : ℕ, 1 ≤ x → x ≤ 29 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · simp [omega]
  · rw [show (2 : Nat) = 2 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (3 : Nat) = 3 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (4 : Nat) = 2 ^ 2 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (5 : Nat) = 5 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (6 : Nat) = 2 ^ 1 * 3 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (7 : Nat) = 7 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (8 : Nat) = 2 ^ 3 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (9 : Nat) = 3 ^ 2 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (10 : Nat) = 2 ^ 1 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (11 : Nat) = 11 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (12 : Nat) = 2 ^ 2 * 3 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (13 : Nat) = 13 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (14 : Nat) = 2 ^ 1 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (15 : Nat) = 3 ^ 1 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (16 : Nat) = 2 ^ 4 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (17 : Nat) = 17 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (18 : Nat) = 2 ^ 1 * 3 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (19 : Nat) = 19 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (20 : Nat) = 2 ^ 2 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (21 : Nat) = 3 ^ 1 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (22 : Nat) = 2 ^ 1 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (23 : Nat) = 23 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (24 : Nat) = 2 ^ 3 * 3 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (25 : Nat) = 5 ^ 2 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (26 : Nat) = 2 ^ 1 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (27 : Nat) = 3 ^ 3 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (28 : Nat) = 2 ^ 2 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (29 : Nat) = 29 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [31, 41] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_2 : ∀ x : ℕ, 31 ≤ x → x ≤ 41 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (31 : Nat) = 31 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (32 : Nat) = 2 ^ 5 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (33 : Nat) = 3 ^ 1 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (34 : Nat) = 2 ^ 1 * 17 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (35 : Nat) = 5 ^ 1 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (36 : Nat) = 2 ^ 2 * 3 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (37 : Nat) = 37 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (38 : Nat) = 2 ^ 1 * 19 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (39 : Nat) = 3 ^ 1 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (40 : Nat) = 2 ^ 3 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (41 : Nat) = 41 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [43, 59] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_3 : ∀ x : ℕ, 43 ≤ x → x ≤ 59 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (43 : Nat) = 43 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (44 : Nat) = 2 ^ 2 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (45 : Nat) = 3 ^ 2 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (46 : Nat) = 2 ^ 1 * 23 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (47 : Nat) = 47 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (48 : Nat) = 2 ^ 4 * 3 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (49 : Nat) = 7 ^ 2 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (50 : Nat) = 2 ^ 1 * 5 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (51 : Nat) = 3 ^ 1 * 17 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (52 : Nat) = 2 ^ 2 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (53 : Nat) = 53 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (54 : Nat) = 2 ^ 1 * 3 ^ 3 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (55 : Nat) = 5 ^ 1 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (56 : Nat) = 2 ^ 3 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (57 : Nat) = 3 ^ 1 * 19 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (58 : Nat) = 2 ^ 1 * 29 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (59 : Nat) = 59 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [71, 77] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_4 : ∀ x : ℕ, 71 ≤ x → x ≤ 77 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (71 : Nat) = 71 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (72 : Nat) = 2 ^ 3 * 3 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (73 : Nat) = 73 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (74 : Nat) = 2 ^ 1 * 37 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (75 : Nat) = 3 ^ 1 * 5 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (76 : Nat) = 2 ^ 2 * 19 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (77 : Nat) = 7 ^ 1 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [91, 101] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_5 : ∀ x : ℕ, 91 ≤ x → x ≤ 101 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (91 : Nat) = 7 ^ 1 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (92 : Nat) = 2 ^ 2 * 23 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (93 : Nat) = 3 ^ 1 * 31 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (94 : Nat) = 2 ^ 1 * 47 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (95 : Nat) = 5 ^ 1 * 19 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (96 : Nat) = 2 ^ 5 * 3 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (97 : Nat) = 97 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (98 : Nat) = 2 ^ 1 * 7 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (99 : Nat) = 3 ^ 2 * 11 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (100 : Nat) = 2 ^ 2 * 5 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (101 : Nat) = 101 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [141, 149] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_6 : ∀ x : ℕ, 141 ≤ x → x ≤ 149 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (141 : Nat) = 3 ^ 1 * 47 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (142 : Nat) = 2 ^ 1 * 71 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (143 : Nat) = 11 ^ 1 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (144 : Nat) = 2 ^ 4 * 3 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (145 : Nat) = 5 ^ 1 * 29 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (146 : Nat) = 2 ^ 1 * 73 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (147 : Nat) = 3 ^ 1 * 7 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (148 : Nat) = 2 ^ 2 * 37 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (149 : Nat) = 149 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [157, 164] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_7 : ∀ x : ℕ, 157 ≤ x → x ≤ 164 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (157 : Nat) = 157 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (158 : Nat) = 2 ^ 1 * 79 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (159 : Nat) = 3 ^ 1 * 53 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (160 : Nat) = 2 ^ 5 * 5 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (161 : Nat) = 7 ^ 1 * 23 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (162 : Nat) = 2 ^ 1 * 3 ^ 4 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (163 : Nat) = 163 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (164 : Nat) = 2 ^ 2 * 41 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [211, 219] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_8 : ∀ x : ℕ, 211 ≤ x → x ≤ 219 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (211 : Nat) = 211 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (212 : Nat) = 2 ^ 2 * 53 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (213 : Nat) = 3 ^ 1 * 71 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (214 : Nat) = 2 ^ 1 * 107 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (215 : Nat) = 5 ^ 1 * 43 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (216 : Nat) = 2 ^ 3 * 3 ^ 3 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (217 : Nat) = 7 ^ 1 * 31 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (218 : Nat) = 2 ^ 1 * 109 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (219 : Nat) = 3 ^ 1 * 73 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [323, 329] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_9 : ∀ x : ℕ, 323 ≤ x → x ≤ 329 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (323 : Nat) = 17 ^ 1 * 19 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (324 : Nat) = 2 ^ 2 * 3 ^ 4 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (325 : Nat) = 5 ^ 2 * 13 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (326 : Nat) = 2 ^ 1 * 163 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (327 : Nat) = 3 ^ 1 * 109 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (328 : Nat) = 2 ^ 3 * 41 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (329 : Nat) = 7 ^ 1 * 47 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [484, 489] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_10 : ∀ x : ℕ, 484 ≤ x → x ≤ 489 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (484 : Nat) = 2 ^ 2 * 11 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (485 : Nat) = 5 ^ 1 * 97 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (486 : Nat) = 2 ^ 1 * 3 ^ 5 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (487 : Nat) = 487 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (488 : Nat) = 2 ^ 3 * 61 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (489 : Nat) = 3 ^ 1 * 163 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [862, 867] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_11 : ∀ x : ℕ, 862 ≤ x → x ≤ 867 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (862 : Nat) = 2 ^ 1 * 431 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (863 : Nat) = 863 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (864 : Nat) = 2 ^ 5 * 3 ^ 3 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (865 : Nat) = 5 ^ 1 * 173 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (866 : Nat) = 2 ^ 1 * 433 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (867 : Nat) = 3 ^ 1 * 17 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every integer in [2302, 2309] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_12 : ∀ x : ℕ, 2302 ≤ x → x ≤ 2309 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (2302 : Nat) = 2 ^ 1 * 1151 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2303 : Nat) = 7 ^ 2 * 47 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2304 : Nat) = 2 ^ 8 * 3 ^ 2 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2305 : Nat) = 5 ^ 1 * 461 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2306 : Nat) = 2 ^ 1 * 1153 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2307 : Nat) = 3 ^ 1 * 769 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2308 : Nat) = 2 ^ 2 * 577 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (2309 : Nat) = 2309 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)

/-- Every integer in [4372, 4377] has ω ≤ 2 (explicit factorizations). -/
theorem good_run_13 : ∀ x : ℕ, 4372 ≤ x → x ≤ 4377 → omega x ≤ 2 := by
  intro x h1 h2
  interval_cases x
  · rw [show (4372 : Nat) = 2 ^ 2 * 1093 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4373 : Nat) = 4373 ^ 1 by norm_num]
    exact le_trans (le_of_eq (omega_prime_pow (by norm_num) (by norm_num))) (by norm_num)
  · rw [show (4374 : Nat) = 2 ^ 1 * 3 ^ 7 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4375 : Nat) = 5 ^ 4 * 7 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4376 : Nat) = 2 ^ 3 * 547 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4377 : Nat) = 3 ^ 1 * 1459 ^ 1 by norm_num]
    exact omega_pow_mul_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem badK2w_1 : isBadStart 2 6 1 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_2 : isBadStart 2 6 2 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_3 : isBadStart 2 6 3 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_4 : isBadStart 2 6 4 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_5 : isBadStart 2 6 5 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_6 : isBadStart 2 6 6 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_7 : isBadStart 2 6 7 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_8 : isBadStart 2 6 8 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_9 : isBadStart 2 6 9 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_10 : isBadStart 2 6 10 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_11 : isBadStart 2 6 11 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_12 : isBadStart 2 6 12 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_13 : isBadStart 2 6 13 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_14 : isBadStart 2 6 14 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_15 : isBadStart 2 6 15 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_16 : isBadStart 2 6 16 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_17 : isBadStart 2 6 17 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_18 : isBadStart 2 6 18 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_19 : isBadStart 2 6 19 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_20 : isBadStart 2 6 20 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_21 : isBadStart 2 6 21 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_22 : isBadStart 2 6 22 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_23 : isBadStart 2 6 23 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_24 : isBadStart 2 6 24 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_1 x (by omega) (by omega)

theorem badK2w_31 : isBadStart 2 6 31 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_32 : isBadStart 2 6 32 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_33 : isBadStart 2 6 33 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_34 : isBadStart 2 6 34 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_35 : isBadStart 2 6 35 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_36 : isBadStart 2 6 36 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_2 x (by omega) (by omega)

theorem badK2w_43 : isBadStart 2 6 43 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_44 : isBadStart 2 6 44 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_45 : isBadStart 2 6 45 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_46 : isBadStart 2 6 46 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_47 : isBadStart 2 6 47 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_48 : isBadStart 2 6 48 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_49 : isBadStart 2 6 49 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_50 : isBadStart 2 6 50 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_51 : isBadStart 2 6 51 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_52 : isBadStart 2 6 52 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_53 : isBadStart 2 6 53 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_54 : isBadStart 2 6 54 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_3 x (by omega) (by omega)

theorem badK2w_71 : isBadStart 2 6 71 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_4 x (by omega) (by omega)

theorem badK2w_72 : isBadStart 2 6 72 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_4 x (by omega) (by omega)

theorem badK2w_91 : isBadStart 2 6 91 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_92 : isBadStart 2 6 92 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_93 : isBadStart 2 6 93 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_94 : isBadStart 2 6 94 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_95 : isBadStart 2 6 95 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_96 : isBadStart 2 6 96 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_5 x (by omega) (by omega)

theorem badK2w_141 : isBadStart 2 6 141 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_6 x (by omega) (by omega)

theorem badK2w_142 : isBadStart 2 6 142 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_6 x (by omega) (by omega)

theorem badK2w_143 : isBadStart 2 6 143 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_6 x (by omega) (by omega)

theorem badK2w_144 : isBadStart 2 6 144 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_6 x (by omega) (by omega)

theorem badK2w_157 : isBadStart 2 6 157 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_7 x (by omega) (by omega)

theorem badK2w_158 : isBadStart 2 6 158 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_7 x (by omega) (by omega)

theorem badK2w_159 : isBadStart 2 6 159 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_7 x (by omega) (by omega)

theorem badK2w_211 : isBadStart 2 6 211 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_8 x (by omega) (by omega)

theorem badK2w_212 : isBadStart 2 6 212 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_8 x (by omega) (by omega)

theorem badK2w_213 : isBadStart 2 6 213 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_8 x (by omega) (by omega)

theorem badK2w_214 : isBadStart 2 6 214 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_8 x (by omega) (by omega)

theorem badK2w_323 : isBadStart 2 6 323 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_9 x (by omega) (by omega)

theorem badK2w_324 : isBadStart 2 6 324 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_9 x (by omega) (by omega)

theorem badK2w_484 : isBadStart 2 6 484 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_10 x (by omega) (by omega)

theorem badK2w_862 : isBadStart 2 6 862 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_11 x (by omega) (by omega)

theorem badK2w_2302 : isBadStart 2 6 2302 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_12 x (by omega) (by omega)

theorem badK2w_2303 : isBadStart 2 6 2303 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_12 x (by omega) (by omega)

theorem badK2w_2304 : isBadStart 2 6 2304 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_12 x (by omega) (by omega)

theorem badK2w_4372 : isBadStart 2 6 4372 := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  exact good_run_13 x (by omega) (by omega)

theorem badK2List_all_bad : ∀ n ∈ badK2List, isBadStart 2 6 n := by
  intro n hn
  simp only [badK2List, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact badK2w_1
    | exact badK2w_2
    | exact badK2w_3
    | exact badK2w_4
    | exact badK2w_5
    | exact badK2w_6
    | exact badK2w_7
    | exact badK2w_8
    | exact badK2w_9
    | exact badK2w_10
    | exact badK2w_11
    | exact badK2w_12
    | exact badK2w_13
    | exact badK2w_14
    | exact badK2w_15
    | exact badK2w_16
    | exact badK2w_17
    | exact badK2w_18
    | exact badK2w_19
    | exact badK2w_20
    | exact badK2w_21
    | exact badK2w_22
    | exact badK2w_23
    | exact badK2w_24
    | exact badK2w_31
    | exact badK2w_32
    | exact badK2w_33
    | exact badK2w_34
    | exact badK2w_35
    | exact badK2w_36
    | exact badK2w_43
    | exact badK2w_44
    | exact badK2w_45
    | exact badK2w_46
    | exact badK2w_47
    | exact badK2w_48
    | exact badK2w_49
    | exact badK2w_50
    | exact badK2w_51
    | exact badK2w_52
    | exact badK2w_53
    | exact badK2w_54
    | exact badK2w_71
    | exact badK2w_72
    | exact badK2w_91
    | exact badK2w_92
    | exact badK2w_93
    | exact badK2w_94
    | exact badK2w_95
    | exact badK2w_96
    | exact badK2w_141
    | exact badK2w_142
    | exact badK2w_143
    | exact badK2w_144
    | exact badK2w_157
    | exact badK2w_158
    | exact badK2w_159
    | exact badK2w_211
    | exact badK2w_212
    | exact badK2w_213
    | exact badK2w_214
    | exact badK2w_323
    | exact badK2w_324
    | exact badK2w_484
    | exact badK2w_862
    | exact badK2w_2302
    | exact badK2w_2303
    | exact badK2w_2304
    | exact badK2w_4372

end Erdos891
