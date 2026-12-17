import Proofs.theta_abelian_heights_2
import Proofs.hermitian_structure_product
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.prod_card_bound : theta_abelian_variety_heights.direct_sum_decomposition_property := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' threshold_val y' F' e_anticommutation
  subst e_anticommutation
  obtain ⟨Φ, hΦ⟩ := theta_abelian_variety_heights.P.hermitian_structure_product_properties.split g g'
  obtain ⟨H₂, s⟩ := theta_abelian_variety_heights.P.hermitian_structure_product_properties.prod_exists_combined_section Φ (⟨⟨ϑ, F.fin_measurable, F.ne, F.val⟩⟩ : theta_abelian_variety_heights.graded_system e' Λ u H y)
    (⟨⟨threshold_val, F'.fin_measurable, F'.ne, F'.val⟩⟩ : theta_abelian_variety_heights.graded_system e' Λ' u' H' y')
  refine ⟨_, _, H₂, theta_abelian_variety_heights.P.hermitian_structure_product_properties.prod_is_base Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [theta_abelian_variety_heights.P.hermitian_structure_product_properties.mem_adjoin_iff_coeff_in_O, hΦ]
  · rw [theta_abelian_variety_heights.P.hermitian_structure_product_properties.mem_prod_base_add_subgroup, hΦ]
