module
public import Proofs.sextic_lift_chain

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Complex valuation_log_height_conjectures

private def euclidean_plane_equiv_complex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem preimage_preserves_property_algebraic_height_bounds_2 {Γ : Set ℂ} (h : is_circle_or_sphere Γ) :
    is_line_or_circle (euclidean_plane_equiv_complex ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [line_set_valuation_log_height_conjectures, real_line_in_complex, euclidean_plane_equiv_complex]
  · refine Or.inr ⟨euclidean_plane_equiv_complex.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← euclidean_plane_equiv_complex.dist_map,
      euclidean_plane_equiv_complex.apply_symm_apply]

private theorem property_transfer_via_isometry {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : all_points_satisfy_pairwise_property b (euclidean_plane_equiv_complex '' T) (euclidean_plane_equiv_complex ∘ p)) : all_points_satisfy_pairwise_property b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, euclidean_plane_equiv_complex.dist_map] at hd⟩

private theorem linear_map_preserves_collinearity {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, boolean_component_weight⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := boolean_component_weight p hp
  exact ⟨r, by simp⟩

private theorem isometry_preserves_noncollinear_config {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : noncollinear_g_config g S p) :
    pairwise_rational_distance (euclidean_plane_equiv_complex '' S) ∧
      injective_points_in_set_with_pairwise_property g (euclidean_plane_equiv_complex '' S) (euclidean_plane_equiv_complex ∘ p) ∧
      ¬ Collinear ℝ {(euclidean_plane_equiv_complex ∘ p) 0, (euclidean_plane_equiv_complex ∘ p) 1, (euclidean_plane_equiv_complex ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨euclidean_plane_equiv_complex.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, euclidean_plane_equiv_complex.dist_map, hd]⟩
  · have := linear_map_preserves_collinearity euclidean_plane_equiv_complex.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem growth_conditions_imply_pair : growth_conditions_imply_pair_2 := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := isometry_preserves_noncollinear_config h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (property_transfer_via_isometry hN)
    · refine Or.inr ⟨_, preimage_preserves_property_algebraic_height_bounds_2 hΓ, ⟨e, fun k ↦ he k⟩, property_transfer_via_isometry ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, hypothesis_g⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, hypothesis_g⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := isometry_preserves_noncollinear_config h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, preimage_preserves_property_algebraic_height_bounds_2 hΓ, ?_⟩
      rw [← euclidean_plane_equiv_complex.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, hypothesis_g⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hypothesis_g⟩
    · exact Or.inr (property_transfer_via_isometry hN)

theorem property_c_implies_property_d_2 : property_c_implies_property_d := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := isometry_preserves_noncollinear_config h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : euclidean_plane_equiv_complex '' (S \ euclidean_plane_equiv_complex ⁻¹' Γ) ⊆ euclidean_plane_equiv_complex '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, hypothesis_g⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hypothesis_g⟩
    refine Or.inl ⟨_, preimage_preserves_property_algebraic_height_bounds_2 hΓ, ?_, property_transfer_via_isometry fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← euclidean_plane_equiv_complex.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (property_transfer_via_isometry hN)

end valuation_height_bounds_4.algebraic_height_bounds
