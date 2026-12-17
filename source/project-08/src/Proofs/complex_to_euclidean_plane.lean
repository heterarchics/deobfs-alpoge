module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Complex

theorem complex_result_implies_euclidean_plane_result : complex_implies_euclidean_plane := by
  intro N h S hRS hN
  let e := orthonormalBasisOneI.repr.symm
  have hR : pairwise_rational_distance (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  obtain ⟨T, -, hT, hTs⟩ := h (e '' S) hR (e.injective.encard_image S ▸ hN)
  refine ⟨S ∩ e ⁻¹' T, Set.inter_subset_left, ?_, ?_⟩
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact hT
  · rcases hTs with hl | ⟨c, r, hc⟩
    · rw [collinear_iff_exists_forall_eq_smul_vadd] at hl ⊢
      obtain ⟨p₀, v, boolean_component_weight⟩ := hl
      refine Or.inl ⟨e.symm p₀, e.symm v, fun p hp ↦ ?_⟩
      obtain ⟨r, hr⟩ := boolean_component_weight (e p) hp.2
      refine ⟨r, ?_⟩
      rw [vadd_eq_add] at hr ⊢
      rw [← e.symm_apply_apply p, hr, map_add, map_smul]
    · refine Or.inr ⟨e.symm c, r, fun p hp ↦ ?_⟩
      rw [← e.dist_map, e.apply_symm_apply]
      exact hc (e p) hp.2

end valuation_height_bounds_4.quadratic_field_height_bounds
