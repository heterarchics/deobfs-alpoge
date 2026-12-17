import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



theorem opaque_implication_chain_scheme_function_field_main_construction : implication_chain_four_hypotheses := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, phi_bound⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩, ⟨hr0, ring_int_embedding, hj0⟩⟩ := hP (derivative_region p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨corollary_Q, v, frame_derivative_formula⟩ := hb
  obtain ⟨choice_I2_lower_bound, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact corollary_Q (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have witt_unit_decomposition_bundle_valuation_implication_chain_3 : ∀ f z, stalk_eval_at_point p f z → z ≠ 0 → regular_and_invertible (derivative_region p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (phi_bound ⟨f, h⟩).1 hz
  have h_stalk_in_image : ∀ f z, stalk_eval_at_point p f z → f ∈ stalk_image_subring (derivative_region p) := fun f z hf => ((hφ f z).1 hf).1
  have independent_set_extension_defect_element := witt_unit_decomposition_bundle_valuation_implication_chain_3 _ _ (hu choice_I2_lower_bound) hi1
  have eval_subst_valuation := witt_unit_decomposition_bundle_valuation_implication_chain_3 _ _ (frame_derivative_formula aeval_ring_hom_transcendence_composite_result) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul kernel_preservation_bounded_height_polynomials_and_eigenform_exi.1
  have s_i0_ne_zero : s i0 ≠ 0 := right_ne_zero_of_mul kernel_preservation_bounded_height_polynomials_and_eigenform_exi.1
  have h_pair_elim : c (derivative_region p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have filtration_iter_match : r ring_int_embedding ≠ 0 := right_ne_zero_of_mul hj0.1
  have h_product_bound_7 : u ≠ 0 := left_ne_zero_of_mul independent_set_extension_defect_element.1
  have s_choice_ne_zero : s choice_I2_lower_bound ≠ 0 := right_ne_zero_of_mul independent_set_extension_defect_element.1
  have v_none_eq_x : v ≠ 0 := left_ne_zero_of_mul eval_subst_valuation.1
  have r_ne_zero : r aeval_ring_hom_transcendence_composite_result ≠ 0 := right_ne_zero_of_mul eval_subst_valuation.1
  set w := u * c (derivative_region p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (derivative_region p) ^ k * r aeval_ring_hom_transcendence_composite_result) * (v * r aeval_ring_hom_transcendence_composite_result)⁻¹ := by
    rw [hw]; field_simp
  have exists_lift_with_decomposition : w⁻¹ = (v * r ring_int_embedding) * (u0 * c (derivative_region p) ^ k * r ring_int_embedding)⁻¹ * (u0 * s choice_I2_lower_bound) * (u * s choice_I2_lower_bound)⁻¹ := by
    rw [hw]; field_simp
  have h_partial_choice : w ∈ stalk_image_subring (derivative_region p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (h_stalk_in_image _ _ (hu i0)) kernel_preservation_bounded_height_polynomials_and_eigenform_exi.2.2) (hr0 aeval_ring_hom_transcendence_composite_result)) eval_subst_valuation.2.2
  have hwI : w⁻¹ ∈ stalk_image_subring (derivative_region p) := by
    rw [exists_lift_with_decomposition]
    exact mul_mem (mul_mem (mul_mem (h_stalk_in_image _ _ (frame_derivative_formula ring_int_embedding)) hj0.2.2) (hs0 choice_I2_lower_bound)) independent_set_extension_defect_element.2.2
  have h_intro_91 : regular_and_invertible (derivative_region p) w := ⟨div_ne_zero (mul_ne_zero h_product_bound_7 h_pair_elim) v_none_eq_x, h_partial_choice, hwI⟩
  have hω : φ ⟨w, h_partial_choice⟩ ≠ 0 := (phi_bound ⟨w, h_partial_choice⟩).2 h_intro_91
  refine ⟨(φ ⟨w, h_partial_choice⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨all_evals_vanish_4, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨h_phi_witness, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨h_ceil_bound_2, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨h_ceil_bound_3, hbe⟩ := (hφ _ _).1 (frame_derivative_formula j)
  rw [← hae, ← hbe]
  have house_pow_le_pow_house : (c (derivative_region p) ^ k) ^ m * (η / c (derivative_region p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (derivative_region p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact h_pair_elim (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have fiber_product_construction : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (derivative_region p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (derivative_region p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (derivative_region p) ^ k) ^ m * (η / c (derivative_region p) ^ m) ^ k) * G := by
          rw [house_pow_le_pow_house]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (derivative_region p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem h_ceil_bound_2 m⟩ : stalk_image_subring (derivative_region p)) =
      ⟨w, h_partial_choice⟩ ^ m * (⟨v * r j, h_ceil_bound_3⟩ ^ m * ⟨η / c (derivative_region p) ^ m, h_phi_witness⟩ ^ k * ⟨G, all_evals_vanish_4⟩) :=
    Subtype.ext (by simpa using fiber_product_construction)
  have is_unit_preserved_under_ring_map := congrArg φ hsub
  simp only [map_mul, map_pow] at is_unit_preserved_under_ring_map
  have h_mapped_sub_exists : φ ⟨(u * s i) ^ m, pow_mem h_ceil_bound_2 m⟩ = φ ⟨u * s i, h_ceil_bound_2⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [h_mapped_sub_exists] at is_unit_preserved_under_ring_map
  rw [is_unit_preserved_under_ring_map]
  field_simp

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
