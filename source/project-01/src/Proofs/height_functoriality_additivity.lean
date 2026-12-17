import Proofs.theta_abelian_heights_2
import Proofs.hermitian_structure_product
set_option autoImplicit false

open Matrix in
theorem theta_abelian_variety_heights.P.functoriality_additivity_from_height_axioms (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (height_bounded_symmetric_assembly : theta_abelian_variety_heights.height_bounded_symmetric) (sum_of_well_defined_families : theta_abelian_variety_heights.height_subadditivity_theta_abelian_variety_heights) (alg : theta_abelian_variety_heights.master_axioms) : theta_abelian_variety_heights.functoriality_and_additivity_property := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' threshold_val y' F' e_anticommutation N hN
    subst e_anticommutation
    obtain ⟨f, hf⟩ := theta_abelian_variety_heights.P.hermitian_structure_product_properties.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => threshold_val (N *ᵥ z)) y F.fin_measurable (theta_abelian_variety_heights.P.hermitian_structure_product_properties.hermitian_congruence_preserves_structure F'.fin_measurable N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, theta_abelian_variety_heights.P.hermitian_structure_product_properties.hermitian_structure_map ⟨⟨threshold_val, F'.fin_measurable, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨theta_abelian_variety_heights.P.hermitian_structure_product_properties.hermitian_pair_additive s s', theta_abelian_variety_heights.P.hermitian_structure_product_properties.finset_inr_embedding hk height_bounded_symmetric_assembly sum_of_well_defined_families B s s'⟩
