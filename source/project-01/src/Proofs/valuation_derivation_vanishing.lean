import Proofs.transcendence_witness
import Proofs.valuation_transcendence_replacement
import Proofs.nested_polynomial_bound

set_option autoImplicit false
namespace transcendence_main_conjectures.computable_field_resolution
theorem valuation_derivation_vanishing (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (adjugate_times_eval : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : transcendence_main_conjectures.bounded_degree_vanishing_implies_membership := by
  refine ⟨_, nested_polynomial_bound_computable, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.auxiliary_denominator_existence main_result_6_2 adjugate_times_eval f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => span_power_monotone_in_bound _ a b (h g u)⟩
end transcendence_main_conjectures.computable_field_resolution
