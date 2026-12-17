module
public import Proofs.factorial_shift_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace factorial_bounds

theorem factorial_plus_b_pos {b : ℤ} {n : ℕ} (hn : b.natAbs < n) :
    0 < (Nat.factorial n : ℤ) + b := by
  have h1 : n ≤ Nat.factorial n := Nat.self_le_factorial n
  omega

theorem factorial_upper_bound_factorial_bounds (hR : radical_upper_bound_by_four_to_omega) {K : ℝ}
    (hK : factorial_plus_b_bound 1 K) {b : ℤ} (hb : b ≠ 0) {n : ℕ} (hn : b.natAbs < n) :
    (Nat.factorial n : ℝ) ≤ (|K| + 1) * |(b : ℝ)| ^ 3 *
      (4 : ℝ) ^ (2 * (n + largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs)) := by
  have kernel_nonzero : (Nat.factorial n : ℤ) + b ≠ 0 := (factorial_plus_b_pos hn).ne'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hK b n hb kernel_nonzero
  rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have delta_bound_hypothesis : (def_abs_int_to_nat ((Nat.factorial n : ℤ) + b) : ℝ) ≤
      (4 : ℝ) ^ largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs := by
    unfold def_abs_int_to_nat
    exact_mod_cast hR _
  have hr0 : (0 : ℝ) ≤ def_abs_int_to_nat ((Nat.factorial n : ℤ) + b) := Nat.cast_nonneg _
  calc (Nat.factorial n : ℝ)
      ≤ K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * def_abs_int_to_nat ((Nat.factorial n : ℤ) + b)) ^ 2 :=
        homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    _ ≤ (|K| + 1) * |(b : ℝ)| *
          ((4 : ℝ) ^ n * |(b : ℝ)| * def_abs_int_to_nat ((Nat.factorial n : ℤ) + b)) ^ 2 := by
        gcongr
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| *
          (4 : ℝ) ^ largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs) ^ 2 := by
        gcongr
    _ = (|K| + 1) * |(b : ℝ)| ^ 3 *
          (4 : ℝ) ^ (2 * (n + largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs)) := by
        ring

end factorial_bounds

open factorial_bounds in
theorem factorial_shift_lower_bound_consequence : factorial_bounds := by
  intro hR hLog ⟨K, hK⟩ b hb
  set A : ℝ := (|K| + 1) * |(b : ℝ)| ^ 3 with hA
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg K])
    (one_le_pow₀ hb1)
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA1
  set T : ℝ := 2 * (1 + 2 * Real.log 4 + Real.log A) with hT
  refine ⟨1 / (4 * Real.log 4), by positivity, max (b.natAbs + 1) ⌈Real.exp T⌉₊, ?_⟩
  intro n hn
  have hn1 : b.natAbs < n := by have := le_max_left (b.natAbs + 1) ⌈Real.exp T⌉₊; omega
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have exp_nilpotent_intertiner : Real.exp T ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hy : T ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos T) exp_nilpotent_intertiner
    rwa [Real.log_exp] at this
  set P := largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs with hP
  have h_log_factorial_bound := factorial_upper_bound_factorial_bounds hR hK hb hn1
  rw [← hA, ← hP] at h_log_factorial_bound
  have hpos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have nonvanishing_log_representation := Real.log_le_log hpos h_log_factorial_bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at nonvanishing_log_representation
  have diophantine_approximation_height_bound_3 := hLog n
  push_cast at nonvanishing_log_representation
  have h1 : (n : ℝ) * (1 + 2 * Real.log 4 + Real.log A) ≤ (n : ℝ) * Real.log n / 2 := by
    have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ n)
    rw [hT] at this
    linarith
  have h2 : Real.log A ≤ (n : ℝ) * Real.log A := by nlinarith
  have h3 : (n : ℝ) * Real.log n ≤ 4 * Real.log 4 * P := by nlinarith
  rw [show 1 / (4 * Real.log 4) * (n : ℝ) * Real.log n = (n : ℝ) * Real.log n / (4 * Real.log 4)
    by ring, div_le_iff₀ (by positivity)]
  linarith

end bounded_height_framework.squarefree_gap_density
