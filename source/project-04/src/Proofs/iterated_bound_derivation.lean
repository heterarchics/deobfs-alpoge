import Proofs.valuation_covering_conditions
import Proofs.valuation_transcendence_replacement
import Proofs.nested_polynomial_bound

set_option autoImplicit false
namespace transcendence_main_conjectures.computable_transcendence_bounds.W
open transcendence_main_conjectures.W transcendence_main_conjectures.computable_field_resolution
theorem iterated_function_upper_bound_algebraic_dependence_bounds (s : ℕ) : case_analysis_map s s s ≤ E (100 ^ 1) s := by
  unfold case_analysis_map
  exact bounded_by_m.mono (j := 14) (.add (.mul (.add (.mul .le_of_le_R (.add (.add (.mul (.mul .le_of_le_R .le_of_le_R) (.mul (.mul .le_of_le_default .le_of_le_R) .le_of_le_R))
    (.mul (.step_succ (.mul (.mul .le_of_le_R (.mul .le_of_le_R (.add .le_of_le_R .le_of_le_R))) .le_of_le_R)) .le_of_le_R)) (.mul .le_of_le_R .le_of_le_R))) (.mul .le_of_le_R (.mul .le_of_le_R (.add .le_of_le_R .le_of_le_R)))) .le_of_le_R) (.mul (.step_succ .le_of_le_R) .le_of_le_R))
theorem unique_derivation_extension_result (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : transcendence_main_conjectures.W.bounded_degree_vanishing_implies_membership := by
  refine ⟨fun s => case_analysis_map s s s, iterated_function_upper_bound_algebraic_dependence_bounds, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.auxiliary_denominator_existence lifted_char_poly_eval monomial_weight f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => span_power_monotone_in_bound _ a b (h g u)⟩
end transcendence_main_conjectures.computable_transcendence_bounds.W
