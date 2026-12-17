module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

private theorem affine_map_preserves_property_quadratic_field_height_bounds_3 {S : Set ℂ} (hS : pairwise_rational_distance S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    pairwise_rational_distance ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem collinear_points_have_real_ratio {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (h_preimage_compl : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, boolean_component_weight⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := boolean_component_weight z hz
  obtain ⟨s, hs⟩ := boolean_component_weight U hU
  have integrality_under_hasse_derivative_property : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 h_preimage_compl.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have cons_le_sum_pairs : v ≠ 0 := right_ne_zero_of_mul integrality_under_hasse_derivative_property
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ cons_le_sum_pairs, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem real_ratio_implies_collinear_decomposition {O U z : ℂ} (h_preimage_compl : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_preimage_compl.symm
  have hasFDeriv_re_of_hasDerivAt : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, hasFDeriv_re_of_hasDerivAt, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem complex_bound_implies_collinear_quadratic_field_height_bounds_3 : complex_bound_implies_collinear_quadratic_field_height_bounds_2 := by
  intro B h_intro_39 S T hS hTS hB hT
  have h_busemann_retraction_2 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have h_one_in_sup : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, product_in_graded_ideal_2, U, hUT, h_preimage_compl⟩ := Set.one_lt_encard_iff_nontrivial.1 h_one_in_sup
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_preimage_compl.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have finrank_eq_3 : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine h_busemann_retraction_2.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, collinear_points_have_real_ratio hT product_in_graded_ideal_2 hUT h_preimage_compl hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS product_in_graded_ideal_2, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨h_witness_4, hz⟩, rfl⟩
          exact ⟨⟨z, h_witness_4, rfl⟩, fun h ↦ hz ⟨h_witness_4, h⟩⟩
      _ ≤ 4 := h_intro_39 _ (affine_map_preserves_property_quadratic_field_height_bounds_3 hS (hTS product_in_graded_ideal_2) (hTS hUT)) h0 h1 finrank_eq_3
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, real_ratio_implies_collinear_decomposition h_preimage_compl hz.2⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
