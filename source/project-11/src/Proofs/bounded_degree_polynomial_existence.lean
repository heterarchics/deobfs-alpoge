import Proofs.filtration_polynomial_witt
import Proofs.witt_vector_filtration_2
import Proofs.teichmuller_valuation_lemmas
import Proofs.witt_vector_lift
import Proofs.finsupp_index_restriction
import Proofs.homogeneous_poly_extraction

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
theorem bound_r_m_N : bounded_degree_polynomial_existence_polynomial_system_degree_bounds := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : multivariate_polynomial_homogeneous.liouville_witt_cardinality.bound_exponent_liouville_witt_cardinality (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    multivariate_polynomial_homogeneous.liouville_witt_cardinality.homogeneous_polynomial_extraction_main (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem proves_main_lemma_statement : main_lemma_statement := weighted_homogeneous_coeff_bound bound_r_m_N evaluation_submodule_membership_result
    witt_vector_divisibility_conditions_hold variable_splitting_coefficient_identity_polynomial_system_degree_bounds_3 variable_splitting_height_bound_polynomial_system_degree_bounds_3

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds

