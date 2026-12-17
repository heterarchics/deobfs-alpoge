import Proofs.diophantine_approximation_bound
import Proofs.gaussian_moment_bounds_2

section

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
open entropy_decomposition_determinant

theorem fourth_moment_standard_gaussian_equals_three_gaussian_moment_pi_bound : fourth_moment_standard_gaussian = 3 := by
  have h := entropy_decomposition_determinant.gaussian_even_moment_formula 2
  norm_num [Nat.doubleFactorial] at h
  simpa [entropy_decomposition_determinant.fourth_moment_standard_gaussian] using h

theorem gaussian_fourth_moment_pi_bound : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ 2000 := by
  rw [fourth_moment_standard_gaussian_equals_three_gaussian_moment_pi_bound]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem divisibility_at_2000 {A : adelic_structure} (d : entropy_structure A) : d.good_curve_structure 2000 :=
  diophantine_approximation_bound_gaussian_diophantine_bounds d gaussian_fourth_moment_pi_bound (by norm_num)

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
