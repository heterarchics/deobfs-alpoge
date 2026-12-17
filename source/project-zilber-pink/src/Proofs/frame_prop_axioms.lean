import Proofs.lie_ideal_theta_series

namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain

structure cumulative_implication_chain_structure : Prop where
  hA1 : bilinear_form_shift_operator.tree_edge
  hA2 : bilinear_form_shift_operator.differential_order
  coeff_map_3 : bilinear_form_shift_operator.differential_order → bilinear_form_shift_operator.coeff_map_ideal_image
  homogeneous_ideal_mem : bilinear_form_shift_operator.prime_coprime_property
  ideal_to_etale : bilinear_form_shift_operator.prime_coprime_property → bilinear_form_shift_operator.etale_subring_valuation
  hB1 : bilinear_form_shift_operator.germ_valuation_axioms
  etale_lifting_3 : bilinear_form_shift_operator.etale_lifting
  p_adic_instances : bilinear_form_shift_operator.general_block_matrix
  integrality_adjoint_kernel : bilinear_form_shift_operator.galois_sum_bound_prop
  chain_link : bilinear_form_shift_operator.germ_valuation_axioms → bilinear_form_shift_operator.etale_lifting → bilinear_form_shift_operator.general_block_matrix → bilinear_form_shift_operator.galois_sum_bound_prop → bilinear_form_shift_operator.completion_graph_closure
  valuation_compat_2 : bilinear_form_shift_operator.eigenvalue_bound_set
  spectrum_map_comp_3 : bilinear_form_shift_operator.zero_sum_existence
  edge_to_component : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.connected_component_subgroup
  monotone_growth_cond : bilinear_form_shift_operator.eigenvalue_bound_set → bilinear_form_shift_operator.connected_component_subgroup → bilinear_form_shift_operator.galois_module_decomposition
  lattice_domain_bound : bilinear_form_shift_operator.lattice_fundamental_domain_bound
  implication_chain_4 : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.coeff_map_ideal_image → bilinear_form_shift_operator.completion_graph_closure → bilinear_form_shift_operator.zero_sum_existence → bilinear_form_shift_operator.connected_component_subgroup → bilinear_form_shift_operator.galois_module_decomposition → bilinear_form_shift_operator.lattice_fundamental_domain_bound → bilinear_form_shift_operator.main_rank_bound
  valuation_bound_4 : bilinear_form_shift_operator.ring_hom_commutes
  nonarch_absval_prop : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.etale_subring_valuation → bilinear_form_shift_operator.m_def_11
  denom_clearing : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.functor_preserves_fn
  bounded_integrality_2 : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.main_rank_bound → bilinear_form_shift_operator.ring_hom_commutes → bilinear_form_shift_operator.m_def_11 → bilinear_form_shift_operator.functor_preserves_fn → bilinear_form_shift_operator.bounded_integrality_of_pairing
  hD0 : bilinear_form_shift_operator.tree_edge → bilinear_form_shift_operator.zero_pos_def
  valuation_descend : bilinear_form_shift_operator.ring_hom_valuation_descend
  symmetric_von_mangoldt : bilinear_form_shift_operator.symmetric_maps_and_von_mangoldt_structure
  hR1 : bilinear_form_shift_operator.bad_reduction_condition
  jac_det_field : bilinear_form_shift_operator.bounded_height_and_index
  hZ2 : bilinear_form_shift_operator.bad_reduction_condition → bilinear_form_shift_operator.bounded_height_and_index → bilinear_form_shift_operator.flattening_exists
  hK0 : bilinear_form_shift_operator.bad_reduction_condition → bilinear_form_shift_operator.kernel_sub
  lie_subalg_bound : bilinear_form_shift_operator.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_3
  fourier_parity : bilinear_form_shift_operator.A_succ2_E1
  implies_euclidean_plane : bilinear_form_shift_operator.symmetric_maps_and_von_mangoldt_structure → bilinear_form_shift_operator.bad_reduction_condition → bilinear_form_shift_operator.grid_pair
  lie_adj_intertwining : bilinear_form_shift_operator.bounded_integrality_of_pairing → bilinear_form_shift_operator.symmetric_maps_and_von_mangoldt_structure → bilinear_form_shift_operator.lie_adjugation_intertwining
  weight_decomp_proximity : bilinear_form_shift_operator.symmetric_maps_and_von_mangoldt_structure → bilinear_form_shift_operator.bad_reduction_condition → bilinear_form_shift_operator.A_succ2_E1 → bilinear_form_shift_operator.weight_decomposition_proximity
  valuation_integrality_spectral_2 : bilinear_form_shift_operator.eigenvalue_bound_set → bilinear_form_shift_operator.bounded_height_and_index → bilinear_form_shift_operator.flattening_exists → bilinear_form_shift_operator.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_3 → bilinear_form_shift_operator.grid_pair → bilinear_form_shift_operator.lie_adjugation_intertwining → bilinear_form_shift_operator.weight_decomposition_proximity → bilinear_form_shift_operator.valuation_integrality_spectral
  hF0 : bilinear_form_shift_operator.ackermann_13
  spectrum_map_composition : bilinear_form_shift_operator.zero_sum_existence → bilinear_form_shift_operator.solve_linear_system
  zmod_two_2 : bilinear_form_shift_operator.zero_sum_existence → bilinear_form_shift_operator.zmod_two
  hD1 : inverse_sq_list → D_one_le_D
  standard_rational_eval : inverse_sq_list → divisibility_base_property → D_one_le_D → standard_and_rational_evaluation
  local_cont_diff_congruence : poly_g
  wronskian_valuation_bounds : divisibility_base_property → self_referential_minimal_divisor → automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds → standard_and_rational_evaluation → bilinear_form_shift_operator.connected_component_subgroup → h_main_conjunction
  term_vzvylp : inverse_sq_list → automorphism_inverse_symplectic_matrix_quadratic_form_bounds → bilinear_form_shift_operator.ackermann_13 → scaled_convexity_bound
  field_descent_to_valuation : field_descent_valuation → lie_lattice_transfer_property_matrix_quadratic_form_bounds → standard_and_rational_evaluation → ad_cubed_eq_ad
  h_implication_3 : symplectic_action_axiom → axiom_equivariance → form_preservation_diophantine
  implication_chain_11 : group_element_matrix_bound → bilinear_form_shift_operator.zmod_two → dvr_uniformizer_order
  gram_det_to_integrality : gram_matrix_determinant → def_integral_approximation_bound → bilinear_form_shift_operator.bounded_height_and_index → polynomial_bound_lie_element
  h_derivation_bounds : inverse_sq_list → pade_approximation_main → analytic_coordinate_subalgebra → gram_matrix_determinant → galois_gl_finite_fiber → field_descent_valuation → axiom_dimension_formula → derivation_commutator_bounds
  h_quadratic_form_lattice_bounds : analytic_coordinate_subalgebra → axiom_dimension_formula → standard_and_rational_evaluation → bilinear_form_shift_operator.flattening_exists → polynomial_bound_lie_element → derivation_commutator_bounds → divisor_count_cubed_bound
  analytic_approx_3 : inverse_sq_list → pade_approximation_main → gram_matrix_determinant → block_matrix_decomposition_2 → transfer_data_structure_lie_adjugation_intertwining → saturation_subalgebra → galois_gl_finite_fiber → analytic_diophantine_approximation
  hK1 : adjoin_range_T
  iterated_tower_bounds_3 : symplectic_action_axiom → pade_approximation_main → gram_matrix_determinant → field_descent_valuation → axiom_equivariance → automorphism_inverse_symplectic_matrix_quadratic_form_bounds → lie_lattice_transfer_property_matrix_quadratic_form_bounds → bilinear_form_shift_operator.kernel_sub → adjoin_range_T → iterated_tower_bounds
  valuation_subring_integrality_8 : inverse_sq_list → symplectic_action_axiom → pade_approximation_main → gram_matrix_determinant → zero_block_matrix → sl2_triple_structure_matrix_determinant_diophantine_approximation → group_element_matrix_bound → ring_hom_row_transfer → valuation_subring_integrality_5 → countable_field_transcendence_bound
  implication_chain_10 : inverse_sq_list → pade_approximation_main → analytic_coordinate_subalgebra → galois_gl_finite_fiber → axiom_dimension_formula → lie_element_determined_by_data
  implies_chain_step : inverse_sq_list → symplectic_action_axiom → pade_approximation_main → analytic_coordinate_subalgebra → gram_matrix_determinant → galois_gl_finite_fiber → field_descent_valuation → axiom_equivariance → group_element_matrix_bound → ring_hom_row_transfer → def_integral_approximation_bound → standard_and_rational_evaluation → bilinear_form_shift_operator.flattening_exists → polynomial_bound_lie_element → countable_field_transcendence_bound → lie_element_determined_by_data → irreducible_triple_structure
  cumulative_implication_4 : symplectic_action_axiom → standard_and_rational_evaluation → bilinear_form_shift_operator.solve_linear_system → diophantine_approximation_and_covering
  field_descent_to_polynomial : inverse_sq_list → analytic_coordinate_subalgebra → field_descent_valuation → polynomial_pairing
  valuation_power_ratio : self_referential_property → symplectic_action_axiom → analytic_coordinate_subalgebra → galois_gl_finite_fiber → axiom_dimension_formula → axiom_equivariance → bilinear_form_shift_operator.flattening_exists → form_preservation_diophantine → polynomial_bound_lie_element → polynomial_nor_bound
  filtered_filtration : degree_bound_and_log_growth
  h_main_hypotheses : conditional_main_property_a
  main_transfer_congruence : conditional_main_property_b
  hCX : second_main_implication_statement

structure Frame : Prop where
  complexification_tensor_lift_2 : inverse_sq_list
  hL2 : symplectic_action_axiom
  pade_approx_main : pade_approximation_main
  analytic_coord_subalg : analytic_coordinate_subalgebra
  gram_det : gram_matrix_determinant
  block_decomp_2 : block_matrix_decomposition_2
  intertwining_data : transfer_data_structure_lie_adjugation_intertwining
  saturation_subalgebra_3 : saturation_subalgebra
  galois_gl_finite_fiber_4 : galois_gl_finite_fiber
  field_descent_valuation_4 : field_descent_valuation
  lie_decomp : axiom_dimension_formula
  axiom_equivariance_3 : axiom_equivariance
  hS1 : zero_block_matrix
  det_diophantine : sl2_triple_structure_matrix_determinant_diophantine_approximation
  alg_dep_matroid_closure : group_element_matrix_bound
  ring_hom_row_transfer_2 : ring_hom_row_transfer
  valuation_subring_integrality_7 : valuation_subring_integrality_5
  bounded_lie_approx_2 : def_integral_approximation_bound
  base_exists_all_c : divisibility_base_property
  torus_shift_covering : self_referential_property
  field_aut_compat : self_referential_minimal_divisor
  symplectic_inverse : automorphism_inverse_symplectic_matrix_quadratic_form_bounds
  aut_trans_group_action : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds
  lie_lattice_transfer : lie_lattice_transfer_property_matrix_quadratic_form_bounds

theorem min_add_x (h : cumulative_implication_chain_structure) (f : Frame) : bounded_N_property ∧ subspace_reduction ∧ (number_theoretic_transfer → trivial_spectrum) := by
  obtain ⟨first_component_4, h_obtained_5, h_third_4, h_obtain_result_3, h_witness_47, h_11, h_obtained_val, h_tuple, h_result_13, h_tuple_elem, h_last_component_7, h_tuple_component_2, w_extra, obtain_component_4, h_last_component_17, h_extra_witness, aux_hyp, h_composition_result, h_obtain_tuple, valuation_basis_expansion_application, h_obtain_2, h_decomposition, h_decomposition_11, h_last_obtained_3⟩ := f
  have h_a1 := h.hA1
  have h_a2 := h.hA2
  have h_applied_18 := h.coeff_map_3 h_a2
  have h_29 := h.homogeneous_ideal_mem
  have apply_2 := h.ideal_to_etale h_29
  have h_b1 := h.hB1
  have field_2 := h.etale_lifting_3
  have h_from := h.p_adic_instances
  have h_field_property := h.integrality_adjoint_kernel
  have h_applied_16 := h.chain_link h_b1 field_2 h_from h_field_property
  have h_field_3 := h.valuation_compat_2
  have h_witness_34 := h.spectrum_map_comp_3
  have h_apply_7 := h.edge_to_component h_a1
  have h_apply_result_2 := h.monotone_growth_cond h_field_3 h_apply_7
  have h_proj := h.lattice_domain_bound
  have apply_all_hypotheses := h.implication_chain_4 h_a1 h_applied_18 h_applied_16 h_witness_34 h_apply_7 h_apply_result_2 h_proj
  have h_field := h.valuation_bound_4
  have h_applied_23 := h.nonarch_absval_prop h_a1 apply_2
  have h_apply_4 := h.denom_clearing h_a1
  have h_main_result_13 := h.bounded_integrality_2 h_a1 apply_all_hypotheses h_field h_applied_23 h_apply_4
  have h_d0_result := h.hD0 h_a1
  have h_field_access := h.valuation_descend
  have h_field_gen_2 := h.symmetric_von_mangoldt
  have hr1_bound := h.hR1
  have h_field_4 := h.jac_det_field
  have h_z2_eq := h.hZ2 hr1_bound h_field_4
  have h_k0 := h.hK0 hr1_bound
  have h_field_6 := h.lie_subalg_bound
  have h_27 := h.fourier_parity
  have h_result := h.implies_euclidean_plane h_field_gen_2 hr1_bound
  have h_applied_17 := h.lie_adj_intertwining h_main_result_13 h_field_gen_2
  have h_applied_2 := h.weight_decomp_proximity h_field_gen_2 hr1_bound h_27
  have h_applied_15 := h.valuation_integrality_spectral_2 h_field_3 h_field_4 h_z2_eq h_field_6 h_result h_applied_17 h_applied_2
  have h_f_zero := h.hF0
  have h_apply_3 := h.spectrum_map_composition h_witness_34
  have h_applied_6 := h.zmod_two_2 h_witness_34
  have h_d1_result := h.hD1 first_component_4
  have h_apply_args := h.standard_rational_eval first_component_4 h_obtain_tuple h_d1_result
  have h_field_2 := h.local_cont_diff_congruence
  have h_applied_20 := h.wronskian_valuation_bounds h_obtain_tuple h_obtain_2 h_decomposition_11 h_apply_args h_apply_7
  have h_apply_5 := h.term_vzvylp first_component_4 h_decomposition h_f_zero
  have h_apply_6 := h.field_descent_to_valuation h_tuple_elem h_last_obtained_3 h_apply_args
  have h_applied_7 := h.h_implication_3 h_obtained_5 h_tuple_component_2
  have h_apply_2 := h.implication_chain_11 h_last_component_17 h_applied_6
  have h_result_23 := h.gram_det_to_integrality h_witness_47 h_composition_result h_field_4
  have h_w_result := h.h_derivation_bounds first_component_4 h_third_4 h_obtain_result_3 h_witness_47 h_result_13 h_tuple_elem h_last_component_7
  have h_applied_22 := h.h_quadratic_form_lattice_bounds h_obtain_result_3 h_last_component_7 h_apply_args h_z2_eq h_result_23 h_w_result
  have h_applied_4 := h.analytic_approx_3 first_component_4 h_third_4 h_witness_47 h_11 h_obtained_val h_tuple h_result_13
  have h_hk1 := h.hK1
  have w_applied := h.iterated_tower_bounds_3 h_obtained_5 h_third_4 h_witness_47 h_tuple_elem h_tuple_component_2 h_decomposition h_last_obtained_3 h_k0 h_hk1
  have h_main_result_8 := h.valuation_subring_integrality_8 first_component_4 h_obtained_5 h_third_4 h_witness_47 w_extra obtain_component_4 h_last_component_17 h_extra_witness aux_hyp
  have h_apply_8 := h.implication_chain_10 first_component_4 h_third_4 h_obtain_result_3 h_result_13 h_last_component_7
  have apply_full_chain := h.implies_chain_step first_component_4 h_obtained_5 h_third_4 h_obtain_result_3 h_witness_47 h_result_13 h_tuple_elem h_tuple_component_2 h_last_component_17 h_extra_witness h_composition_result h_apply_args h_z2_eq h_result_23 h_main_result_8 h_apply_8
  have h_4 := h.cumulative_implication_4 h_obtained_5 h_apply_args h_apply_3
  have h_applied_9 := h.field_descent_to_polynomial first_component_4 h_obtain_result_3 h_tuple_elem
  have h_expansion_result := h.valuation_power_ratio valuation_basis_expansion_application h_obtained_5 h_obtain_result_3 h_result_13 h_last_component_7 h_tuple_component_2 h_z2_eq h_applied_7 h_result_23
  have h_field_5 := h.filtered_filtration
  have e := h.h_main_hypotheses h_obtain_tuple valuation_basis_expansion_application h_obtained_5 h_witness_47 h_tuple_elem h_apply_args h_field_2 h_d0_result h_field_access h_applied_15 h_applied_20 h_apply_5 h_apply_6 h_applied_7 h_apply_2 h_w_result h_applied_22
  have t := h.main_transfer_congruence h_obtain_tuple valuation_basis_expansion_application h_obtained_5 h_tuple_component_2 h_composition_result h_applied_20 h_applied_7 h_applied_4 w_applied apply_full_chain h_4 h_applied_9 h_expansion_result
  exact ⟨e, t, h.hCX h_w_result h_field_5 e t⟩

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
