import Proofs.normed_base_field
import Proofs.char_two_valuation_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem lemma_b_implication_holds : lemma_b_implication_def := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, s2_computable⟩ ⟨d1, d2⟩
  haveI := hR.field_is
  obtain ⟨C, hx, hz, -⟩ := hR.exists_constants_matching_data h2
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  obtain ⟨m, cm, hm⟩ := (element_in_image_of_embedding.unit_of_nat 2 : element_in_image_of_embedding (2 : unit_ball_subring_valuation_derivation_core K (a 1))).H_sq_root four_pos
  have nm : pair_lift_map (1 / 4) = cross_pair_norm m := (pow_left_inj₀ (function_positivity _).le (norm_nonneg_valuation_derivation_core _) four_ne_zero).1 (by
    rw [power_identity_half _ 4 1 (by norm_num), ← norm_pow_valuation_derivation_core, hm, C.norm_of_two_eq_half, pow_one])
  obtain ⟨k, eval2_hom_from_base, noetherian_implies_factorization_opaque⟩ := cm.val
  rw [nm, noetherian_implies_factorization_opaque, element_a2_minus_one, ← hz] at d1
  rw [nm, noetherian_implies_factorization_opaque, element_a0_minus_a1, ← hx] at d2
  replace d1 : cross_pair_norm (C.z - 1) ≤ cross_pair_norm m := d1.valuation_lt_r.trans noetherian_implies_factorization_opaque.ge
  replace d2 : cross_pair_norm (C.x - twentieth_root_of_J K (a 1)) ≤ cross_pair_norm m := d2.valuation_lt_r.trans noetherian_implies_factorization_opaque.ge
  obtain ⟨s, hs, -, log2_color_count⟩ := cm.factor_unit_valuation_le d1
  obtain ⟨r, hr, -, full_step_window_sub⟩ := cm.factor_unit_valuation_le d2
  replace log2_color_count := log2_color_count 1 (by gg)
  replace full_step_window_sub := full_step_window_sub 1 (by gg)
  have N : solution_structure_valuation_derivation_core C m 1 s (r - s) :=
    ⟨cm, element_in_image_of_embedding.one_2, log2_color_count, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.main_comparison full_step_window_sub
  have p0 : 0 < ‖k‖ := (norm_pos_of_ne_zero_valuation_derivation_core N.mu_is_nonzero).trans_eq noetherian_implies_factorization_opaque
  have drop_first_var_aeval : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have nonunit_shift_preserves_nonunit : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using bounded_by_power_set.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← eval2_hom_from_base]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (nonunit_shift_preserves_nonunit k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have g23_has_valuation_one : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (nonunit_shift_preserves_nonunit (-c / k))
    have product_le_exponential := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le g23_has_valuation_one (nonunit_shift_preserves_nonunit (-c / k))) (nonunit_shift_preserves_nonunit c))
    have card_le_two_pow_threshold := mul_lt_one_of_lt_of_le u1 g23_has_valuation_one
    rw [← map_mul] at product_le_exponential card_le_two_pow_threshold
    convert u.map_add_lt product_le_exponential card_le_two_pow_threshold using 2
    rw [map_mul, map_add]; ring
  have g2 : mem_gauss_valuation_set 2 (r ^ 2 + r * twentieth_root_of_J K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (norm_nonneg_valuation_derivation_core _) (Le_implies_valuation_le le_rfl) hu u1 s2_computable h4).trans_lt h1
  have product_le_c_m_sq_both_le_m : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← noetherian_implies_factorization_opaque, ← norm_pow_valuation_derivation_core, hm, C.norm_of_two_eq_half]; norm_num)
  have g23_has_valuation_one : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← noetherian_implies_factorization_opaque, ← nm]; exact c1
  have product_le_exponential : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b product_le_c_m_sq_both_le_m)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le g23_has_valuation_one (one_le_mul_of_one_le_of_one_le g23_has_valuation_one product_le_exponential))

end bounded_height_framework.valuation_derivation_core
