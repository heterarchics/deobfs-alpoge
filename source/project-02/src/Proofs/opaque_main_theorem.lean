import Proofs.schmidt_frame_properties

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open reduced_basis_valuation

theorem core_conjunction (h1 : implies_to_main_conjecture_and_valuation_frame_2) (h2 : prop_h_cone_bound_implication_chain) (h3 : implies_val_to) (h4 : implies_to_main_conjecture_and_valuation_frame_4) (h5 : implies_to_main_conjecture_and_valuation_frame_5) (reduction_coordinate_height_dichotomy : implies_to_main_conjecture_and_valuation_frame_6)
    (h7 : uniform_to_system) (z_sub_x_ne_zero : span_membership_valuation_bounds) (h_sub_ne_zero : implies_to_main_conjecture_and_valuation_frame_9) (eval_sum_result_2 : master_bundle_implies_galois_boundedness) (hd_one_one : prop_a1_main_conjecture_and_valuation_frame) (h12 : prop_a2_main_conjecture_and_valuation_frame)
    (h13 : prop_a3_main_conjecture_and_valuation_frame) (one_minus_s_sq : intermediate_prop_a) (h_pow_le_3 : prop_a5_main_conjecture_and_valuation_frame) (pow_k_eq_16 : prop_a6_main_conjecture_and_valuation_frame) (apply_bound_lemma : alternative_eight_prop_implication_chain) (one_le_pow_eighteen : prop_a8_main_conjecture_and_valuation_frame) (u_pow_pos : base_and_condition_implies_result)
    (h_pow_le_pow_9 : prop_a10_main_conjecture_and_valuation_frame) (h21 : prop_a11_main_conjecture_and_valuation_frame) (blocks_eq : prop_is_h) (h23 : prop_a13_main_conjecture_and_valuation_frame) (h_sq_le_pow4 : prop_chain_to_height_implication_chain) (linear_bound_sq : pair_implication_galois_bound) (h_pos_anti : prop_a16_main_conjecture_and_valuation_frame)
    (h_exp_lower_bound_2 : prop_separation) (h_is_integral_14 : vinogradov_frame_invertibility_implication) (hundred_q_pow_le : implication_approximation_to_step) (t_pow_bound : hypothesis_to_opaque_result_2) (h31 : prop_a4_implication_chain) (h32 : curve_bijection_implies_bounded_determinant)
    (h_inter_prop : inter_prop_j) (im_lower_bound_relaxation : prop_chain_to_lattice_reduction_valuation_main_results_3) (h_iterate_product_bound_2 : implication_chain_to_main_conjecture_and_valuation_frame_4) (h_radical_pos : full_axioms_to_frame_compat_prop) (h_fact_dvd : implication_chain_to_sieve_bilinear_intersection_axioms_5) (h_pow_mono_2 : main_conjecture_five_hypotheses_prop)
    (q_pow_scaled_lambda : main_approximation_implication_chain) :
    main_prop_structure → coordinate_jacobian_bound → Val.entropy_admissibility → main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → modular_action_structure → valuation_data_structure_transcendence_setup → galois_scheme_definitions ∧ main_conjecture_statement_scheme_height_bounds_3 := fun k n v p t s l f =>
  have h_interp_eval : schmidt_subspace_property := h1 v.poly
  have place_good : analytic_extension_into_cone := h2 k.def_X v.index_indicator
  have h_frame_bound_2 : frame_valuation_bound_property := h3 k.def_X v place_good
  have h_eval_bound_8 : frame_evaluation_bound_property := h4 k.def_X v v.poly_eval_formula h_interp_eval place_good
  have points' : injective_nonzero_galois_stable := h5 k.def_X v.entropy_admissibility_2 place_good h_frame_bound_2 h_eval_bound_8
  have h_finset_enumerated : finset_enumerated_by := reduction_coordinate_height_dichotomy k.def_X v.index_indicator
  have h_sub_equiv_mapped : sub_equiv_mapped_inductive := h7 t.row_at_label points'
  have h_local_mult_closure : local_multiplication_closure_localization_main_results := z_sub_x_ne_zero k.def_X t place_good points'
  have h_delta_bound_5 : delta_bound_property := h_sub_ne_zero l.1 t points' h_local_mult_closure
  have h_galois_bounded : boundedness_under_galois_maps := eval_sum_result_2 t
  have h_integral_5 : algebraic_integrality_boundedness := hd_one_one t h_galois_bounded
  have shift_le_x : trivial_square_zero_spec := h12 t.row_at_label
  have h_separable_11 : separable_derivation_existence := h13 k.def_X
  have volume' : valuation_dimension_and_covering_bounds := one_minus_s_sq k.combined_axioms l.2.1 t points'
  have h_convex_comb_2 : main_structure_unitary_approximation_setup := h_pow_le_3 k n l.1 l.2.2.1 f h_delta_bound_5 shift_le_x h_separable_11 volume'
  have h_pushforward_prop : ultraproduct_pushforward_property := pow_k_eq_16 s
  have inner' : bounded_to_subring := apply_bound_lemma t s h_integral_5 shift_le_x h_convex_comb_2 h_pushforward_prop
  have h_height_axioms : adelic_height_axioms := one_le_pow_eighteen v.entropy_admissibility_2 p
  have h_prime_sum_bounded_2 : prime_sum_bounded_measurable := u_pow_pos p h_height_axioms
  have iterated_deriv_bound : uniform_height_bound_for_interpolation := h_pow_le_pow_9 p h_height_axioms
  have h_eval_condition : evaluation_identity_condition := h21 k.def_X v.index_indicator t.row_at_label
  have level' : finite_intermediate_fields := blocks_eq t s h_finset_enumerated h_integral_5 h_eval_condition
  have height_bound_main_3 : uniform_height_bound_statement_main_conjecture_and_valuation_frame := h23 p t.row_at_label points' h_finset_enumerated h_height_axioms iterated_deriv_bound h_eval_condition level'
  have upper' : high_rank_index_type := h_sq_le_pow4 t.row_at_label points' h_sub_equiv_mapped h_delta_bound_5 h_height_axioms h_eval_condition
  have local_finite_subset_witness : local_finite_subset_existence := linear_bound_sq k.def_X k.kappa_formula
  have h_linear_func_exists : linear_functional_existence_main_conjecture_and_valuation_frame := h_pos_anti k.def_X v.index_indicator place_good
  have structure_uniqueness_property : finite_separation_property := h_exp_lower_bound_2 k.def_X v v.poly_eval_formula place_good
  have h_vanishing_sums : frame_determinant_invertibility := h_is_integral_14 t.row_at_label h_linear_func_exists structure_uniqueness_property
  have first' : congruence_subgroups_units := hundred_q_pow_le s local_finite_subset_witness h_vanishing_sums
  have down' : base_change_mth_power := t_pow_bound s
  have up' : le_pow_two := h31 k.def_X s h_vanishing_sums
  have opaque_main_result_conclusion : number_field_p_adic_transfer := h32 s h_vanishing_sums down'
  have close' : approx_pair_def := h_inter_prop t s points' h_finset_enumerated h_integral_5 down'
  have start' : derivation_kernel_nonzero_intersection := im_lower_bound_relaxation p t s first' down' opaque_main_result_conclusion close'
  have h_analytic_bounds_2 : analytic_inequality_bounds := h_iterate_product_bound_2 s h_finset_enumerated h_sub_equiv_mapped
  have h_bound_63 : permutation_agreement_data := h_radical_pos l.1 s points' h_finset_enumerated h_sub_equiv_mapped
  have h_aux_bounds : existence_of_constant_A2 := h_fact_dvd p s shift_le_x h_pushforward_prop inner' h_prime_sum_bounded_2 upper' up' h_analytic_bounds_2 h_bound_63
  have second' : main_conjecture_prop := h_pow_mono_2 l.2.2.2 level' start' h_aux_bounds
  have h_galois_scheme : galois_scheme_definitions := q_pow_scaled_lambda p height_bound_main_3 second'
  ⟨h_galois_scheme, second'⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
