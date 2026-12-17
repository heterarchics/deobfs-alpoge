import Mathlib
import Proofs.hecke_character_lseries
import Proofs.ep_zeta_functional_eq
import Proofs.hecke_l_decomposition
import Proofs.l_function_growth_bounds
import Proofs.exp_sq2_growth_hecke

namespace invariant_function_structure

theorem hecke_functional_equation_main_result : Hecke_functional_equation_and_growth := by
  intro K _ _ c
  obtain ⟨ξ, hξ, h_deriv_at_slope, hnp, -⟩ := mellin_transform_zeta.completed_L_function_properties c
  exact ⟨⟨ξ, hξ, h_deriv_at_slope, hnp⟩, mellin_transform_zeta.hecke_L_function_polynomial_growth_bound c⟩

end invariant_function_structure
