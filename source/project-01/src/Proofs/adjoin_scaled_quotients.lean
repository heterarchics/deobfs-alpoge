import Proofs.valuation_wronskian_bound_2
import Proofs.dual_derivations_transcendence_3
import Proofs.transcendence_basis_replacement
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

theorem ratio_in_field (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) : derivation_approximation_framework.homomorphism_height_bound := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement (singleton_transcendence_basis tr top)
  obtain ⟨m, m0, g, g_at_base, h⟩ := (sigma_tendsto_at_top K L gt.1 Unit _ D ⟨gt.1, singleton_transcendence_basis tr top, du⟩ Unit fun _ => t).1 gt
  refine rational_infinite_2_divisibility tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 g_at_base fun O adjugate_times_eval o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨adjugate_times_eval, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [wronskian_2x2, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
