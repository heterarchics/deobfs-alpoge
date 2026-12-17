module
public import Proofs.height_bound_exponential

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem main_result_49 (hE : coefficient_logarithmic_bounds) (hL : real_value_lower_bounds) (hM : exponential_to_base_bound) :
    prop_double_sequence_implication := by
  intro T hT q n f hsep hq H h_coeff_vanishes_3 hH a b hab kernel_nonzero
  subst hq
  have delta_bound_hypothesis : (0 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold resultant_bound_coeff
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := hL f hd n a b kernel_nonzero
      _ = 1 * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right house_one_le_one_house_function_and_theta_polynomials delta_bound_hypothesis
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab kernel_nonzero
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n h_coeff_vanishes_3) delta_bound_hypothesis

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
