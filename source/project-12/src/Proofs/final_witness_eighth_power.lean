import Proofs.quartic_valuation_dependence
import Proofs.valuation_cancellation
import Proofs.root_power_identity

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem final_witness_holds : final_witness := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, q_bracket_bound, pm_identity, ev_negation_identity⟩, k₂, x₂, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩
  haveI := hR.field_is
  obtain ⟨C, hx, hz, -⟩ := hR.exists_constants_matching_data h2
  have two : ((2 : unit_ball_subring_valuation_derivation_core K (a 1)) : F) = 2 := map_ofNat (unit_ball_subring_valuation_derivation_core K (a 1)).subtype 2
  have alg_closed_sqrt : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧
      cross_pair_norm g = ‖c‖ ∧ cross_pair_norm (g ^ n) = cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧ cross_pair_norm g = ‖c‖ :=
      ⟨unit_ball_embedding c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), unit_ball_embedding_is_integral _ _, rfl, norm_of_unit_ball_embedding _ _⟩
    refine ⟨g, a1, a2, a3, valuation_eq_of_sub_lt ?_⟩
    rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.norm_of_two_eq_half]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨unit_ball_embedding c (this.trans (max_le h.le le_rfl)), unit_ball_embedding_is_integral _ _, rfl⟩
  obtain ⟨ω, h_omega, hω⟩ := (element_in_image_of_embedding.unit_of_nat 2 : element_in_image_of_embedding (2 : unit_ball_subring_valuation_derivation_core K (a 1))).H_sq_root (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have option_indexed_sequence : element_in_image_of_embedding w := hw ▸ h_omega.pow 2
  have valuation_8_eq_4_mul_2 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have base_valuation : w ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using valuation_8_eq_4_mul_2.symm)
  have h_iterate_bound_4 : max (pair_lift_map (7 / 4)) 0 = cross_pair_norm (w ^ 14) := by
    rw [max_eq_left (function_positivity _).le, hw, ← pow_mul, norm_pow_valuation_derivation_core,
      sixteenth_root_power_identity (norm_nonneg_valuation_derivation_core _) (by rw [← norm_pow_valuation_derivation_core, hω, C.norm_of_two_eq_half]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : unit_ball_subring_valuation_derivation_core K (a 1)}, element_in_image_of_embedding g → cross_pair_norm (g ^ 4) = cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) → ∃ p, element_in_image_of_embedding p ∧ g = w ^ 2 * p ∧ cross_pair_norm p = 1 :=
    fun {g} cg h => by
      have e : cross_pair_norm (g ^ 4) = cross_pair_norm ((w ^ 2) ^ 4) := h.trans (congrArg cross_pair_norm (by linear_combination -valuation_8_eq_4_mul_2))
      have e' := norm_le_of_pow_norm_le four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (option_indexed_sequence.pow 2).factor_unit_valuation_le (norm_le_of_pow_norm_le four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (norm_le_one_valuation_derivation_core _) (le_of_not_gt fun b => e'.not_gt ((option_indexed_sequence.pow 2).lower_tail_sup (pow_ne_zero 2 base_valuation) b))⟩
  obtain ⟨μ, h_homogeneous_dynamics, h_mu_eq, h_mu_no_fixed, chart_existence⟩ := alg_closed_sqrt v 8 (by norm_num) v1
  replace chart_existence := chart_existence.trans (congrArg cross_pair_norm valuation_8_eq_4_mul_2.symm)
  have pair_descent : cross_pair_norm μ = cross_pair_norm w := le_antisymm (norm_le_of_pow_norm_le (by norm_num) chart_existence.le) (norm_le_of_pow_norm_le (by norm_num) chart_existence.ge)
  have p0 : 0 < cross_pair_norm μ := (norm_pos_of_ne_zero_valuation_derivation_core base_valuation).trans_eq pair_descent.symm
  have hμ : cross_pair_norm μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← norm_pow_valuation_derivation_core, chart_existence, valuation_8_eq_4_mul_2, C.norm_of_two_eq_half]; norm_num)
  rw [← h_mu_no_fixed, ← h_mu_eq, element_a2_minus_one, ← hz] at v2
  rw [← h_mu_no_fixed, ← h_mu_eq, element_a0_minus_a1, ← hx] at v3
  replace v2 : cross_pair_norm (C.z - 1 - μ * (1 + twentieth_root_of_J K (a 1))) < cross_pair_norm μ := v2.valuation_lt_r h2 p0
  replace v3 : cross_pair_norm (C.x - twentieth_root_of_J K (a 1) - μ * (1 + twentieth_root_of_J K (a 1))) < cross_pair_norm μ := v3.valuation_lt_r h2 p0
  have m1 : cross_pair_norm (C.z - 1) ≤ cross_pair_norm μ := (congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 v2.le (valuation_mul_le_left μ (1 + twentieth_root_of_J K (a 1))))
  have max_val_second_pair : cross_pair_norm (C.x - twentieth_root_of_J K (a 1)) ≤ cross_pair_norm μ := (congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 v3.le (valuation_mul_le_left μ (1 + twentieth_root_of_J K (a 1))))
  obtain ⟨b, hb, -⟩ := h_homogeneous_dynamics.factor_unit_valuation_le m1
  obtain ⟨b', hb', -⟩ := h_homogeneous_dynamics.factor_unit_valuation_le max_val_second_pair
  obtain ⟨K₁, c1, e1⟩ := un k₁ q_bracket_bound
  obtain ⟨K₂, matrix_divisibility_implies_subspace_preservation, e2⟩ := un k₂ four_arg_typed_product
  obtain ⟨X₁, four_element_fin_vector, ratio_bilinear_derivation_difference, -, witt_vector_generator_root_height_bounds_3_2⟩ := alg_closed_sqrt x₁ 4 (by norm_num) pm_identity
  obtain ⟨X₂, shifted_cl_index, bounded_rational_projection_from_linear_map, -, u4⟩ := alg_closed_sqrt x₂ 4 (by norm_num) field_extension_rational_function_closure
  obtain ⟨p, cp, rfl, p_is_nonunit⟩ := fr four_element_fin_vector witt_vector_generator_root_height_bounds_3_2
  obtain ⟨q, int_to_rat_coe, rfl, squared_wronskian_determinant⟩ := fr shifted_cl_index u4
  rw [← hx, ← hz, ← e1, ← ratio_bilinear_derivation_difference] at ev_negation_identity
  rw [← hx, ← hz, ← e2, ← bounded_rational_projection_from_linear_map] at pointwise_has_witness
  replace ev_negation_identity : cross_pair_norm (C.x ^ 2 + K₁ * twentieth_root_of_J K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ cross_pair_norm (w ^ 14) := (ev_negation_identity.Le_valuation_le_max_r_zero h2).trans_eq h_iterate_bound_4
  replace pointwise_has_witness : cross_pair_norm (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * twentieth_root_of_J K (a 1))) ≤ cross_pair_norm (w ^ 14) := (pointwise_has_witness.Le_valuation_le_max_r_zero h2).trans_eq h_iterate_bound_4
  obtain ⟨r, hr, -⟩ := (option_indexed_sequence.pow 14).factor_unit_valuation_le ev_negation_identity
  obtain ⟨s, hs, -⟩ := (option_indexed_sequence.pow 14).factor_unit_valuation_le pointwise_has_witness
  obtain ⟨derivation_pair_in_closure, total_scale, al, f1, f2, d1, d2, d3, two_le_W3_two_pow_2, complex_sum_le, g1, g2, unit_valuation_of_u3, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := C.sum_inl_extension (a := b) (b := b') (s := s) h_homogeneous_dynamics
    (by linear_combination hb) (by linear_combination hb')
    (h_homogeneous_dynamics.valuation_lt_of_unit_mul ((congrArg cross_pair_norm (by linear_combination -hb)).trans_lt v2))
    (h_homogeneous_dynamics.valuation_lt_of_unit_mul ((congrArg cross_pair_norm (by linear_combination -hb')).trans_lt v3)) option_indexed_sequence valuation_8_eq_4_mul_2 pair_descent cp int_to_rat_coe c1 matrix_divisibility_implies_subspace_preservation p_is_nonunit squared_wronskian_determinant hr
    (by linear_combination hs)
  obtain ⟨parameter_y_at_least_one, y2, -, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp⟩ := existence_of_eighth_root_solution C d1 d2 d3 two_le_W3_two_pow_2 complex_sum_le g1 g2 unit_valuation_of_u3 (max_val_second_pair.trans_lt hμ) (m1.trans_lt hμ) analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result auxiliary_lie_divisor_coefficient_bound main_hypotheses_implication_lie_lattice_entry_bounds
  refine vanishing_implies_dependence_valuation_derivation_core a hR.1.one parameter_y_at_least_one y2 al (congrArg Subtype.val aeval_ring_hom_transcendence_composite_result) (congrArg Subtype.val j_cusp_form_discriminant_decay)
    ((congrArg Subtype.val unit_valuation_of_u3).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val h_main_implication
  · rw [← hx, ← hz]; exact congrArg Subtype.val commutator_prop_imp

end bounded_height_framework.valuation_derivation_core
