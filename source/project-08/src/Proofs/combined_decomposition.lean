module
public import Proofs.collinear_cospherical_decomposition

@[expose] public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Complex

theorem combined_decomposition_main_result : combined_decomposition_property := by
  intro N B h_local_bound_3 twisted_period_cond S hRS hN
  obtain ⟨T, hTS, cumulative_implication, hl | ⟨c, r, hc⟩⟩ := h_local_bound_3 S hRS (lt_of_le_of_lt (by norm_cast; omega) hN)
  · exact ⟨T, hTS, Or.inl ⟨hl, cumulative_implication⟩⟩
  have hB : (B : ℕ∞) < T.encard := by
    by_contra! h_equivariant_perm
    have : S.encard ≤ ((N + B + 4 : ℕ) : ℕ∞) := by
      calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
        _ ≤ 4 + B := add_le_add cumulative_implication h_equivariant_perm
        _ ≤ _ := by norm_cast; omega
    exact (lt_of_lt_of_le hN this).false
  let e := orthonormalBasisOneI.repr.symm
  have hR : pairwise_rational_distance (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  have hcos : EuclideanGeometry.Cospherical (e '' T) := by
    refine ⟨e c, r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [e.dist_map]
    exact hc p hp
  obtain ⟨T', -, h_decomp_witness, c', r', hc'⟩ :=
    twisted_period_cond (e '' S) (e '' T) hR (Set.image_mono hTS) (e.injective.encard_image T ▸ hB) hcos
  refine ⟨S ∩ e ⁻¹' T', Set.inter_subset_left, Or.inr ⟨⟨e.symm c', r', fun p hp ↦ ?_⟩, ?_⟩⟩
  · rw [← e.dist_map, e.apply_symm_apply]
    exact hc' (e p) hp.2
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact h_decomp_witness

end valuation_height_bounds_4.quadratic_field_height_bounds
