import Mathlib
import Proofs.hecke_character_lseries
import Proofs.ep_zeta_functional_eq
import Proofs.hecke_l_decomposition
import Proofs.l_function_growth_bounds
import Proofs.analytic_continuation

namespace invariant_function_structure

theorem hecke_L_function_growth_bound : Hecke_L_growth_bound := by
  intro K _ _ c ξ hξ h_deriv_at_slope
  obtain ⟨poly_family, h_aeval_eq_6, completed_l_prop, -, -, ⟨C, hC⟩, -⟩ := mellin_transform_zeta.completed_L_function_properties c
  have h : ξ = poly_family := mellin_transform_zeta.analytic_continuation_agreement hξ h_aeval_eq_6 fun s hs ↦ by rw [h_deriv_at_slope s hs, completed_l_prop s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end invariant_function_structure
