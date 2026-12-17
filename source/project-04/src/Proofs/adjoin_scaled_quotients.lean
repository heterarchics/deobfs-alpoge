import Proofs.valuation_wronskian_bound_2
import Proofs.dual_derivations_transcendence_3
import Proofs.transcendence_basis_replacement
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open transcendence_bounded_freeness.dual_pair_separation.J

theorem quotient_set_of_family (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) : derivation_approximation_framework.eventually_prime_field_condition := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement (singleton_transcendence_basis tr top)
  obtain ⟨m, m0, g, degree_bound_s, h⟩ := (sigma_tendsto_at_top K L gt.1 Unit _ D ⟨gt.1, singleton_transcendence_basis tr top, du⟩ Unit fun _ => t).1 gt
  refine eigenvalue_is_rational tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 degree_bound_s fun O monomial_weight o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨monomial_weight, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [wronskian_det_derivation_valuation_bounds_6, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
