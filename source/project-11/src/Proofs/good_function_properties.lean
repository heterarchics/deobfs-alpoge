import Proofs.core_approximation_bound

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open malle_conjecture_number_field_counting multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework

def good_function_properties (C : ℕ → ℕ) : Prop :=
    ramification_counting C ∧ fixed_discriminant_counting C ∧ discriminant_bound_counting C ∧
  index_restricted_counting C ∧ class_group_torsion_bound_number_field_counting_bounds_3 C

theorem mul_rpow_le_of_le {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds

end
