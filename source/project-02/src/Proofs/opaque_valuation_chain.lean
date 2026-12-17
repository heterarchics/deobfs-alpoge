import Proofs.sigma_embedding_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem merge_two_families (k : main_prop_structure) (it : existence_of_bilinear_form_scheme_height_bounds) (h1 : ramification_data_hahn_series_order_ramification) (h2 : frame_element_transcendence) (h3 : approximation_by_derivation) (h4 : uniform_derivation_witness) (h5 : norm_existence_from_finset)
    (reduction_coordinate_height_dichotomy : summable_log_weighted) (h7 : place_log_inequality) (z_sub_x_ne_zero : linear_map_valuation_transfer) (h_sub_ne_zero : graded_index_type) (eval_sum_result_2 : main_implication_framework) (hd_one_one : witt_vector_valuation_span) (h12 : is_cluster_center) (h13 : multi_step_construction)
    (one_minus_s_sq : frame_valuation_bounds) (h_pow_le_3 : frame_valuation_power_bounds) (pow_k_eq_16 : valuation_frame_properties) : valuation_data_structure_transcendence_setup := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have extended_model := k.combined_axioms.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * genus_2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus_2 Ω F - 2 with chi_differentiable_at
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, h_witness_111, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := extended_model.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.def_X.infinitely_many_valuations_2 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have nonvanishing_log_representation := reduction_coordinate_height_dichotomy L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.monic_degree_bound
    exact ⟨c, fun v frame_derivative_formula => hc v ((hball b v).1 frame_derivative_formula)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', imaginary_part_lower, hst, total_coeff_degree⟩ :=
    z_sub_x_ne_zero L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ nonvanishing_log_representation (by positivity)
  have s1 : finite_dg_structure ((1 / 3 : ℝ) • y) := extended_model.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : finite_dg_structure ((-χ / 3) • lift_scale_factor ν E.Ξ) := extended_model.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : finite_dg_structure ((1 / 3 : ℝ) • y + (-χ / 3) • lift_scale_factor ν E.Ξ) := extended_model.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : step_mean ((1 / 3 : ℝ) • y + (-χ / 3) • lift_scale_factor ν E.Ξ) = 1 / 3 * step_mean y + -χ / 3 * step_mean (lift_scale_factor ν E.Ξ) := by
    rw [extended_model.integral_axioms_2.add _ _ s1 s2, extended_model.integral_axioms_2.smul _ _ hy, extended_model.integral_axioms_2.smul _ _ hls]
  obtain ⟨m1, double_poly_map, implication_chain_7⟩ := h_sub_ne_zero L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ => by
    have := hl b m m' (fun v frame_derivative_formula => p1 v ((hball b v).1 frame_derivative_formula)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) two_pow_le_ack_three
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_witness_54, G, hS⟩ := eval_sum_result_2 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((pow_k_eq_16 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := hd_one_one L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' imaginary_part_lower
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz h_witness_54 m1 double_poly_map implication_chain_7
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := one_minus_s_sq L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have eval_one_neg_three_sum_twelve := h_pow_le_3 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have eval_one_plus_three_sum_twelve := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at eval_one_plus_three_sum_twelve
  have eval_zero_neg_poly_eq_t_minus_three_sq := mul_le_mul_of_nonneg_right total_coeff_degree hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at eval_zero_neg_poly_eq_t_minus_three_sq
  linarith

theorem core_conjunction
    (extended_scheme_to_norm_existence_proof : scheme_structure_implies_norm_existence) (extended_scheme_implies_summable_log_weight : scheme_structure_implies_summable_log_weighted) (implication_a_to_b_extended_scheme_cofinal_bounds : axioms_imply_matrix_determinant_norm_bound) (final_implication_result : determinant_bound_implies_submodule_image_norm_bound) (implication_a_to_f_established : scheme_structure_implies_approximate_basis)
    (main_result_instance_extended_scheme_cofinal_bounds : scheme_structure_implies_invertible_matrix_diagonal_bound) (main_result_prop_f_g_to_i : implication_prop_f_g_to_i) (extended_scheme_structure_implies_opaque_property : implication_e_f_i_j) (hyperelliptic_data_implies_invertible_matrix : implication_h_to_invertible_matrix)
    (valuation_divisibility_axioms_holds : alias_valuation_divisibility_axioms) (module_conclusion_implies_bilinear_height : implication_h_m_to_bilinear_height) (instance_extended_scheme_cofinal_bounds_2 : implication_h_m_to_height_pair) (master_implies_log_height_inequality : alias_log_height_inequality)
    (tensor_span_reflection_holds : prop_alias_tensor_span_reflection) (implication_q_p_r_to_s : implication_q_p_r_to_no_universal_valuation) (a_h_m_to_t_implication_proof : implication_h_m_to_exponential_projection) (implication_chain_a_holds_extended_scheme_cofinal_bounds : implication_chain_four_hypotheses_to_conclusion_a) (implication_chain_b_instance : implication_chain_three_hypotheses_to_conclusion_b)
    (implication_chain_c_instance : implication_chain_three_hypotheses_to_conclusion_c) (trivial_implication : implication_chain_seven_hypotheses_to_conclusion_d) (implication_chain_e_result : multidegree_valuation) (prop_chain_to_ac_theorem : prop_chain_to_ac) (valuation_extension_implication_instance : cond_a_implies_b_d_e)
    (extended_scheme_implies_valuation_power_identity : main_implication_3_extended_scheme_cofinal_bounds) (main_result_179 : local_implication_double_a) (main_implication_5_extended_scheme_cofinal_bounds_3 : main_implication_5_extended_scheme_cofinal_bounds_2) (spec_map_residue_field_lifting : implies_to_main_conjecture_and_valuation_frame_5)
    (extended_scheme_to_galois_injectivity_chain : main_implication_7_extended_scheme_cofinal_bounds) (galois_stable_factorization_proved : main_implication_8_extended_scheme_cofinal_bounds) (main_implication_9_extended_scheme_cofinal_bounds_3 : main_implication_9_extended_scheme_cofinal_bounds_2) (lift_preservation_opaque_consequence : main_implication_10) (local_prop_implication_instance : main_implication_11)
    (hyperelliptic_coefficient_decomposition_implication : prop_implication_a_extended_scheme_cofinal_bounds_2) (main_result_prop_implication_b : prop_implication_a_extended_scheme_cofinal_bounds_3) (three_hypotheses_bounded_degree_result : prop_implication_b_extended_scheme_cofinal_bounds) (valuation_bound_implication_d : prop_implication_c_extended_scheme_cofinal_bounds)
    (implication_e_holds_extended_scheme_cofinal_bounds : prop_implication_d_extended_scheme_cofinal_bounds) (extended_scheme_implies_base_field_approximation : prop_implication_e_extended_scheme_cofinal_bounds) (valuation_sum_identity_conditional_extended_scheme_cofinal_bounds : prop_implication_f_extended_scheme_cofinal_bounds) (prop_implication_h_extended_scheme_cofinal_bounds_3 : prop_implication_g_extended_scheme_cofinal_bounds)
    (prop_implication_i_trivial_result : prop_implication_h_extended_scheme_cofinal_bounds_2) (instance_extended_scheme_cofinal_bounds_3 : extended_scheme_implies_holomorphic_change) (main_result_76 : main_implication_chain_extended_scheme_cofinal_bounds) (extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_2 : extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_3)
    (extended_scheme_structure_implies_cofinal_bound_main : extended_scheme_implies_cofinal_bound_existence) (main_result_placeholder_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_image_transfer) (measure_image_compatibility_extended_scheme_cofinal_bounds_2 : extended_scheme_implies_measure_image_compatibility) (implication_to_holds_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_subset_monotone)
    (opaque_theorem_8 : implies_bounded_lifting) (prop_implication_chain : implies_fg_condition) (opaque_implication_chain_theorem_extended_scheme_cofinal_bounds : prop_implication_extended_scheme_cofinal_bounds_3) (extended_scheme_valuation_compatibility : extended_scheme_hyperelliptic_implication_prop) (extended_scheme_implies_uniform_domain : prop_four_hypothesis_chain)
    (main_result_57 : prop_implication_extended_scheme_cofinal_bounds_6) (main_result_b : main_number_theoretic_result) (main_result_c : long_chain_implies_uniform_derivation_witness) (valuation_subring_linear_dependence_criterion_extended_scheme_cofinal_bounds_2 : prop_alias) (extended_scheme_implies_elementary_generator_valuation : prop_implication_extended_scheme_cofinal_bounds_7)
    (main_result_a : valuation_transfer_implication_chain) (main_implication_chain_for_bounding_function : prop_implication_extended_scheme_cofinal_bounds_8) (prop_implication_chain_proved : prop_implication_extended_scheme_cofinal_bounds_9) (opaque_main_result_7 : prop_implication_extended_scheme_cofinal_bounds_10) (main_result_bilinear_form_upper_bound : bilinear_form_degree_bound_implication)
    (inter_section_prop_j_h_k : prop_j_h_k) (cluster_center_implication : cluster_center_existence_implication) :
    main_prop_structure → hyperelliptic_data_bundle → valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2 → existence_of_bilinear_form_scheme_height_bounds → existence_of_module_approximation → main_inequality_scheme_height_bounds → valuation_data_structure_transcendence_setup := by
  intro k valuation_extension_property_via_adjoin product_cardinality_term it pointwise_eq_of_set_family sigma_fst_is_nat_fn
  have valuation_bound_12 : norm_existence_from_finset := extended_scheme_to_norm_existence_proof k
  have h_log_summable : summable_log_weighted := extended_scheme_implies_summable_log_weight k
  have h_adic_sup_norm : place_log_inequality := implication_a_to_b_extended_scheme_cofinal_bounds k
  have non_arch_seminorm : sup_norm_on_module := final_implication_result k h_adic_sup_norm
  have span_independence : approximate_basis_existence := implication_a_to_f_established k
  have h_triangular_factor : triangular_factorization_fin := main_result_instance_extended_scheme_cofinal_bounds k
  have h_val_approx_disc : approximate_valuation_extension := main_result_prop_f_g_to_i k valuation_extension_property_via_adjoin h_triangular_factor
  have valuation_transfer_2 : linear_map_valuation_transfer := extended_scheme_structure_implies_opaque_property k non_arch_seminorm span_independence h_val_approx_disc
  have h_val_prop : invertible_matrix_existence := hyperelliptic_data_implies_invertible_matrix k valuation_extension_property_via_adjoin
  have valuation_axioms_2 : valuation_divisibility_axioms := valuation_divisibility_axioms_holds
  have h_hyperelliptic_bounded : bilinear_height_inequality := module_conclusion_implies_bilinear_height k valuation_extension_property_via_adjoin valuation_axioms_2
  have h_val_bound_attainment : height_pair_extraction := instance_extended_scheme_cofinal_bounds_2 k valuation_extension_property_via_adjoin valuation_axioms_2
  have kaehler_generators : kaehler_differential_generators := master_implies_log_height_inequality
  have h_span_decomp : tensor_span_reflection := tensor_span_reflection_holds
  have h_derivation_4 : no_universal_valuation_witness := implication_q_p_r_to_s product_cardinality_term kaehler_generators h_span_decomp
  have h_witt_span : witt_vector_valuation_span := a_h_m_to_t_implication_proof k valuation_extension_property_via_adjoin valuation_axioms_2
  have h_integrality_2 : base_case_generators_span := implication_chain_a_holds_extended_scheme_cofinal_bounds k valuation_extension_property_via_adjoin valuation_axioms_2 h_derivation_4
  have graded_basis_construction : graded_family_basis_construction := implication_chain_b_instance k valuation_extension_property_via_adjoin valuation_axioms_2
  have h_upper_tri : upper_triangular_repr := implication_chain_c_instance k valuation_extension_property_via_adjoin valuation_axioms_2
  have diophantine_bounded : gradient_vanishing_mod_ideal := trivial_implication k valuation_extension_property_via_adjoin valuation_axioms_2 h_triangular_factor h_hyperelliptic_bounded h_val_bound_attainment h_upper_tri
  have h_multi_step : multi_step_construction := implication_chain_e_result k valuation_extension_property_via_adjoin valuation_axioms_2 pointwise_eq_of_set_family sigma_fst_is_nat_fn h_triangular_factor h_val_prop h_integrality_2 graded_basis_construction diophantine_bounded
  have h_geometric_data : geometric_data := prop_chain_to_ac_theorem k valuation_extension_property_via_adjoin
  have val_div_identities : countability_condition := valuation_extension_implication_instance k valuation_extension_property_via_adjoin h_geometric_data
  have h_module_action : module_action_scalar_compat := extended_scheme_implies_valuation_power_identity k valuation_extension_property_via_adjoin
  have alg_indep_heights : valuation_zero_splitting := main_result_179 k valuation_extension_property_via_adjoin
  have norm_valuation_bounds : norm_valuation_module_bounds := main_implication_5_extended_scheme_cofinal_bounds_3 k valuation_extension_property_via_adjoin alg_indep_heights
  have additive_point_functor_2 : injective_nonzero_galois_stable := spec_map_residue_field_lifting k valuation_extension_property_via_adjoin
  have h_partial_frac : partial_fraction_valuation := extended_scheme_to_galois_injectivity_chain k valuation_extension_property_via_adjoin alg_indep_heights additive_point_functor_2
  have h_shifted_derivation : shifted_derivation_valuation := galois_stable_factorization_proved k valuation_extension_property_via_adjoin
  have conj_val_derivations : solution_to_translation := main_implication_9_extended_scheme_cofinal_bounds_3 k valuation_extension_property_via_adjoin val_div_identities h_shifted_derivation
  have span_lift_preservation : Span := lift_preservation_opaque_consequence k valuation_extension_property_via_adjoin h_shifted_derivation
  have h_val_submodule_mem : local_ideal_axiom := local_prop_implication_instance k valuation_extension_property_via_adjoin
  have involution_valuation_result : involution_valuation_bounds := hyperelliptic_coefficient_decomposition_implication k valuation_extension_property_via_adjoin
  have local_factor_trivial : target_witness_existence := main_result_prop_implication_b k valuation_extension_property_via_adjoin h_geometric_data span_lift_preservation h_val_submodule_mem involution_valuation_result
  have h_conj_fixed_field : conjugation_fixed_field_valuation := three_hypotheses_bounded_degree_result k valuation_extension_property_via_adjoin h_module_action
  have span_invariance_result : module_action_span_invariance := valuation_bound_implication_d k valuation_extension_property_via_adjoin h_module_action
  have h_scaled_decomp : scaled_pair_decomposition_2 := implication_e_holds_extended_scheme_cofinal_bounds k valuation_extension_property_via_adjoin
  have sup_norm_span_eq : base_field_approximation := extended_scheme_implies_base_field_approximation k
  have h_valuation_cond_6 : unit_quotient_valuation_residue := valuation_sum_identity_conditional_extended_scheme_cofinal_bounds k valuation_extension_property_via_adjoin
  have valuation_span_subring_2 : valuation_span_subring := prop_implication_h_extended_scheme_cofinal_bounds_3 k valuation_extension_property_via_adjoin h_module_action h_valuation_cond_6
  have h_frame_invertible : matrix_is_condition := prop_implication_i_trivial_result k
  have h_sym_data : symmetry_data_matrix_quadratic_forms_3 := instance_extended_scheme_cofinal_bounds_3 k
  have mirror_pair_struct : ramification_data_hahn_series_order_ramification := main_result_76 k valuation_extension_property_via_adjoin
  have frame_transcendence : frame_element_transcendence := extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_2 k
  have h_conjugated_derivation : cofinal_bound_existence := extended_scheme_structure_implies_cofinal_bound_main k
  have valuation_auto_transfer : derivation_image_transfer := main_result_placeholder_extended_scheme_cofinal_bounds k
  have h_galois_descent_2 : galois_descent_valuation_frame := measure_image_compatibility_extended_scheme_cofinal_bounds_2 k
  have subadditive_weight : subadditive_monotone_function_weight_system_pairing_2 := implication_to_holds_extended_scheme_cofinal_bounds k
  have scale_params_inst : scale_params := opaque_theorem_8 k
  have dual_basis_matrix_2 : approximation_data_dual_basis_matrix_structure := extended_scheme_implies_uniform_domain k
  have h_val_reduction : dominated_by_weights := main_result_57 k valuation_extension_property_via_adjoin
  have h_heights : mordell_heights_and_laurent_derivatives := valuation_subring_linear_dependence_criterion_extended_scheme_cofinal_bounds_2
  have val_frame_props : valuation_frame_properties := extended_scheme_implies_elementary_generator_valuation k
  have h_growth_height : exp_dominance_condition := main_implication_chain_for_bounding_function k valuation_extension_property_via_adjoin val_frame_props
  have h_height_bound_7 : height_bound_via_rank_and_bilinear_form := prop_implication_chain_proved k h_heights val_frame_props h_growth_height
  have h_frame_valuation_bounds : frame_valuation_bounds := opaque_main_result_7 k valuation_extension_property_via_adjoin val_frame_props
  have frame_bounds : frame_valuation_power_bounds := main_result_bilinear_form_upper_bound k valuation_extension_property_via_adjoin h_module_action h_val_reduction val_frame_props h_frame_valuation_bounds
  have is_cluster_center_2 : is_cluster_center := cluster_center_implication k frame_transcendence val_frame_props h_height_bound_7 h_frame_valuation_bounds frame_bounds
  have short_pl_rules : rules_have_short_pl := main_conclusion_from_eleven_hypotheses_integral_section_main norm_valuation_bounds h_partial_frac conj_val_derivations local_factor_trivial h_conj_fixed_field span_invariance_result
    h_scaled_decomp sup_norm_span_eq valuation_span_subring_2 h_frame_invertible h_sym_data
  have h_bounded_height_struct_4 : bounded_height_number_field_structure := prop_implication_chain k valuation_extension_property_via_adjoin val_frame_props
  have h_integral_span_val : integer_span_valuation := opaque_implication_chain_theorem_extended_scheme_cofinal_bounds k valuation_extension_property_via_adjoin val_frame_props
  have h_val_compat_7 : cone_type := extended_scheme_valuation_compatibility k valuation_extension_property_via_adjoin val_frame_props h_integral_span_val
  have h_bounded_height_4 : approximation_by_derivation := main_result_b k h_geometric_data short_pl_rules h_conjugated_derivation valuation_auto_transfer h_galois_descent_2 h_val_reduction
  have uniform_witness : uniform_derivation_witness := main_result_c k h_conjugated_derivation valuation_auto_transfer h_galois_descent_2 subadditive_weight scale_params_inst h_bounded_height_struct_4 h_integral_span_val h_val_compat_7 dual_basis_matrix_2
  have h_gen_norm : graded_index_type := main_result_a k h_conjugated_derivation h_galois_descent_2 h_integral_span_val h_heights val_frame_props
  have main_implication_9 : main_implication_framework := inter_section_prop_j_h_k k valuation_extension_property_via_adjoin valuation_axioms_2 val_frame_props h_integral_span_val
  exact merge_two_families k it mirror_pair_struct frame_transcendence h_bounded_height_4 uniform_witness valuation_bound_12 h_log_summable h_adic_sup_norm valuation_transfer_2 h_gen_norm main_implication_9 h_witt_span is_cluster_center_2
    h_multi_step h_frame_valuation_bounds frame_bounds val_frame_props

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
