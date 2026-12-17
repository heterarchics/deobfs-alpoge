module
public import Proofs.height_bound_exponential

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem height_bound_implies_T_function_reduction (hE : coefficient_logarithmic_bounds) (hL : real_value_lower_bounds) (hP : exponential_to_power_bound) :
    T_function_reduction_proposition := by
  intro T hT f hsep H n hH a b hab kernel_nonzero
  have delta_bound_hypothesis : (0 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (exponential_bound_base_equal_sums_powers_main T f.natDegree H n : ℝ) := by
      unfold exponential_bound_base_equal_sums_powers_main
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := hL f hd n a b kernel_nonzero
      _ ≤ (exponential_bound_base_equal_sums_powers_main T f.natDegree H n : ℝ) *
            (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := le_mul_of_one_le_left delta_bound_hypothesis hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab kernel_nonzero
      _ ≤ (exponential_bound_base_equal_sums_powers_main T f.natDegree H n : ℝ) *
            (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) delta_bound_hypothesis

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
