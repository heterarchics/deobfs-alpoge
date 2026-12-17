import Proofs.witt_vector_jacobian_3
import Proofs.weighted_sum_generating_fn
import Proofs.witt_vector_frobenius

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

theorem good_measure_existence_for_prime (p : ℕ) [Fact p.Prime] : existence_of_good_measure p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := substitution_coefficient_estimates.exists_nnnnonneg_root_of_two_inv
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_z_nonneg, h_radial_scaling_diff⟩ := substitution_coefficient_estimates.euler_product_nonzero_finite p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, h_z_nonneg, h_radial_scaling_diff, fun i y =>
    ⟨substitution_coefficient_estimates.weighted_euler_product_bound_power_two p s l hx i y,
      substitution_coefficient_estimates.weighted_sum_bound_inequality p s l hl hx1 hx i y⟩⟩

theorem witt_vector_frobenius_compatibility_in_char_p (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    witt_vector_frobenius_compatibility p K :=
  substitution_coefficient_estimates.ghost_component_triple_property p K

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
