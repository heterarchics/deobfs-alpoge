module

public import Proofs.galois_sieve_bound
public import Proofs.galois_field_decomposition
public import Proofs.sieve_convolution_main

@[expose] public section

noncomputable section

namespace spectral_character_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem holds_spectral_character_approximation_3 (hq : main_sieve_bound_statement) (hh : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) : galois_sieve_bound_statement L := by
  intro w₀ β₀ hβ₀ h_weakly_holomorphic
  obtain ⟨ϖ, hgen, hconj, extended_node_to_base⟩ := is_rat_approximation_projection_norm_quasirandom_bounds.equivariant_lift_to_generated (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ h_weakly_holomorphic
  obtain ⟨c₁', C', tag_minus_scaled_lt_c, hB⟩ := is_rat_approximation_projection_norm_quasirandom_bounds.combined_error_bound_box_coordinate_decomposition w₀ ϖ hβ₀ h_weakly_holomorphic hc₁ C
  refine ⟨c₁', C', tag_minus_scaled_lt_c, fun ϑ δ h_threshold_pos hδ A => ?_⟩
  set approx_ring_hom_properties : ℝ := max A 0 with lt_max_right
  have h_poly_coeff_nonneg : 0 ≤ approx_ring_hom_properties := le_max_right _ _
  obtain ⟨h_main_bound_4, delta_g_bound, hB1⟩ := hB ϑ h_threshold_pos δ hδ
  obtain ⟨h₀', approximation_bound_5, h_q_plus_one_bound⟩ := hQ ϑ h_main_bound_4 h_threshold_pos delta_g_bound (3 * approx_ring_hom_properties + 12)
  refine ⟨max h₀' (2 * approx_ring_hom_properties + 8), lt_max_of_lt_left approximation_bound_5, fun a => ?_⟩
  obtain ⟨aQ, box_theta_transform, card_lower_bound_5⟩ := h_q_plus_one_bound a
  obtain ⟨h_ring_hom_approx, etale_lifting_3⟩ := hB1 approx_ring_hom_properties a aQ h_poly_coeff_nonneg
  obtain ⟨c₀, h_main_sieve, hc₀, hR1⟩ := is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_theorem_sieve_cone_convolution_main_constructions w₀ hgen hconj extended_node_to_base hβ₀ h_weakly_holomorphic approx_ring_hom_properties a aQ h_ring_hom_approx h_poly_coeff_nonneg
  obtain ⟨a', x₂, p_adic_instances⟩ := etale_lifting_3 c₀ h_main_sieve
  obtain ⟨c, mat_vec_eq_delta, valuation_compat⟩ := hR1 box_theta_transform
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, h_quotient_prop⟩ := card_lower_bound_5 B
  obtain ⟨x₁, valuation_compat_expansion⟩ := valuation_compat B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη eta_bound n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have eta_le_x_pow : η ≤ x ^ (-h₀') :=
    le_trans eta_bound (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_trace_eq_2 : η ≤ x ^ (-(2 * approx_ring_hom_properties + 8)) :=
    le_trans eta_bound (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_n_le_x_pow : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 h_threshold_pos.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, h_ball_bound_2, top_val_eq, h_final_bound_6⟩ := h_quotient_prop x hxQ η hη eta_le_x_pow n hn h_n_le_x_pow
  obtain ⟨⟨hK1, h_degree_bound_10, h_param_ineq_2, h_fourth_component_9, h_bound_16, h_top_val⟩, hfin⟩ :=
    p_adic_instances x hx₂ η hη h_trace_eq_2 n hn1 hn hn' N M f hN hM hsize h_ball_bound_2 top_val_eq
  refine ⟨is_rat_approximation_projection_norm_quasirandom_bounds.good_cardinality N n M (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x), is_rat_approximation_projection_norm_quasirandom_bounds.bad_cardinality N n M (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x),
    is_rat_approximation_projection_norm_quasirandom_bounds.good_shifted_function (n := n) (M := M) f (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x),
    is_rat_approximation_projection_norm_quasirandom_bounds.bad_slice_function (n := n) (M := M) f (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x) η x, hK1, h_degree_bound_10, h_param_ineq_2, h_fourth_component_9, h_bound_16, h_top_val, ?_⟩
  intro w hw sc h h_intro_21 τ q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one J
  obtain ⟨G, m, ν, sc', hnz, h_val_compat, h_extra_prop, one_le_val, h_omega_ge_half, hn'', hT', coroot_commutes_with_other_e, hτ', h_root_data, h_extra_20, h_root_data_2, obtain_remainder, ⟨h_decomp_12⟩,
    rational_submodule_ext, h_nonneg_12, h_pow_le_one, hnx, term_evmoge⟩ :=
    valuation_compat_expansion x hx₁ η hη h_trace_eq_2 n hn1 hn' N M f hN hM hsize h_ball_bound_2 w hw sc h h_intro_21 q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
  haveI := hnz
  have norm_le_one_2 : 1 ≤ h := h_val_compat.shift_join.2.2.2.2.2.2.1
  obtain ⟨⟨epsilon_minus_one_mem, h_witness_72, h_diff_on_aeval, he, h_bound_ge, b_le_g⟩, zmod_two_2, ext_2, coord_projection_conv⟩ :=
    hfin h norm_le_one_2 one_le_val q (is_rat_approximation_projection_norm_quasirandom_bounds.q_ceil_m_squared q (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x) (x ^ c₀) m) integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one h_extra_20 obtain_remainder ν h_nonneg_12 h_pow_le_one τ
  have hP := h_final_bound_6 (is_rat_approximation_projection_norm_quasirandom_bounds.q_ceil_m_squared q (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x) (x ^ c₀) m) h_extra_20 h_root_data_2 w.omega_is_good sc' h h_root_data
  have eps_times_one_minus_eps_zero : (0 : ℝ) ≤ x ^ (-(3 * approx_ring_hom_properties + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := is_rat_approximation_projection_norm_quasirandom_bounds.feasible_set_def w sc h f q (is_rat_approximation_projection_norm_quasirandom_bounds.choose_gal_lift approx_ring_hom_properties x) w₀ ϖ h_val_compat τ hN hM hn1 rational_submodule_ext eps_times_one_minus_eps_zero epsilon_minus_one_mem h_witness_72
    (h_diff_on_aeval.trans h_extra_prop) h_nonneg_12 he (h_bound_ge.trans h_extra_prop) (b_le_g.trans h_extra_prop) term_evmoge sc' h_omega_ge_half hn'' hT' coroot_commutes_with_other_e hτ' hP ⟨h_decomp_12⟩ x hnx J
  exact is_rat_approximation_projection_norm_quasirandom_bounds.large_sieve_condition.mono hW zmod_two_2 ext_2
    (coord_projection_conv.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end spectral_character_approximation
