import Proofs.diophantine_axiom_framework
import Proofs.ideal_saturation_frames
import Proofs.valuation_height_reduction_2

namespace ideal_saturation_main_theorems

structure auxiliary_data_spectral_sl2_analytic : Prop extends diophantine_full_statement_extends_hypotheses where
  cramer : cramer_rule_determinant
  construct_jacket_instance : combinatorial_structure_probabilistic_independence_bounds_2
  unit_ratio_nonvanishing : is_denominator
  ideal_char_result : characterization_ideal_saturation_main_theorems
  solutions : flatness_lift_property
  reg : is_regular_at_valuation_homogeneous_polynomials_3
  nullstellensatz_exists : nullstellensatz_certificates_exist
  nonvanishing_det : nonvanishing_det_condition
  valuation_gl_invariance : valuation_GL_invariance
  fraction_ring_transfer_2 : fraction_ring_transfer
  h_invariance_props : invariance_properties
  tangent : trivial_square_zero_spec
  covering_slice : derivation_coefficient_control
  base : Base
  consistent_selection_sum : reduction_to_finite_valuation_sets
  analytic_extension_4 : analytic_extension_property_ideal_saturation_main_theorems
  extract_coefficient : analytic_family_derivative_compatibility
  differentiable_function_lipschitz_bound : norm_bound_on_ball
  eval_poly_ring_hom : bivariate_eval_subalgebra
  finite_prime_ideal_witness : uniform_boundedness_principle
  valuation_axiom_6 : valuation_axiom_system
  flat_implies_chain : flat_implies_good_prime_chain
  good_prime_chain : generated_ideal_good_prime_chain
  derive : derivation_extension_from_jacobian_ideal_saturation_main_theorems_2
  ratio : most_zeros_in_height_bound
  witness_basis : valuation_witness_basis_over_subring
  closure : integral_span
  stable_form_prop : stable_form_properties
  unit_gl_preservation : stable_form_unit_gl_preservation
  stable_form_bound_2 : stable_form_bound
  ideal_saturation : ideal_decomposition_ideal_saturation_main_theorems
  h_gl_entry_bound : gl_entry_height_bound
  quotient_property : chain_and_tails_property
  growth_implies_bound : coefficient_height_control
  global : global_stability_from_local
  valuation_bound_derivation : valuation_bound_with_derivations_derivation_frame_existence
  derivation_axioms_2 : derivation_frame_existence.derivation_axioms
  E_element_sum_zero : derivation_frame_existence.filter_structure_shift_lift_convexity
  flow : derivation_frame_existence.local_extension_map
  gram_det_props : derivation_frame_existence.gram_determinant_properties
  finite_cover_val_subring : derivation_frame_existence.finite_cover_valuation_subring
  log_deriv_decomp : derivation_frame_existence.logarithmic_derivative_decomposition
  derivation_stabilizing_submodule : derivation_frame_existence.existence_of_good_subalgebras
  lift_to_QD : derivation_frame_existence.ultraproduct_transfer_framework
  valuation_facts : derivation_frame_existence.valuation_theoretic_facts
  height_bound_14 : derivation_frame_existence.height_bound_properties_derivation_frame_existence
  height_bound_expression_valuation_height_bounds_5 : derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence
  dualBasis : derivation_frame_existence.derivations_existence_statement
  reduce_to_single_pivot : derivation_frame_existence.dual_extension_main_theorem
  h_bounded_degree_galois : derivation_frame_existence.bounded_degree_galois_closure

structure irreducibility_data : Prop where
  main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension
  div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework
  valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework
  height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework
  rel : derivation_approximation_framework.poly_property_implication
  sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity
  to_function : derivation_approximation_framework.main_height_theorem_statement
  pow : derivation_approximation_framework.steinberg_definition
  submatrix_top_left_sum_type : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework
  implies_valuation_derivation_transfer_3 : derivation_approximation_framework.matrix_rank_condition
  single_element : derivation_approximation_framework.real_span_of_B

structure closure_axioms_structure : Prop where
  rings : auxiliary_data_spectral_sl2_analytic → finite_set_extension_ideal_saturation_main_theorems
  valuation_transfer_6 : auxiliary_data_spectral_sl2_analytic → smooth_implies_integrally_closed_ideal_saturation_main_theorems_3
  dvr_characterization_of_range : auxiliary_data_spectral_sl2_analytic → discrete_val_ring_membership
  h_subalgebra_smooth : auxiliary_data_spectral_sl2_analytic → ratio_subalgebra_smooth
  fraction_ring_smooth : auxiliary_data_spectral_sl2_analytic → fraction_ring_smooth_existence
  cone_finite_set_vanishing : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range
  witt_vector_polynomial_construction : auxiliary_data_spectral_sl2_analytic → derivation_duality_property
  local_ring_unit_property_2 : auxiliary_data_spectral_sl2_analytic → local_ring_unit_property
  patches : auxiliary_data_spectral_sl2_analytic → smooth_implies_integrally_closed_ideal_saturation_main_theorems_3 → fraction_ring_smooth_existence → derivation_duality_property → local_ring_unit_property → coordinate_ratio_extension → existence_of_auxiliary_solution
  descent_field : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_homogeneity_and_generation
  descent_nonvanishing : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_nonvanishing
  descent_growth_bound : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_bounded_growth
  option_eval_helper : auxiliary_data_spectral_sl2_analytic → valuation_transfer_main
  change_of_variables_partition : auxiliary_data_spectral_sl2_analytic → holomorphic_polynomial_eval
  null : auxiliary_data_spectral_sl2_analytic → multivariate_ideal_membership
  derivation_identity : auxiliary_data_spectral_sl2_analytic → valuation_transfer_main → transcendence_basis_derivation_identity
  root_sep_bounds : auxiliary_data_spectral_sl2_analytic → holomorphic_polynomial_eval → multivariate_ideal_membership → transcendence_basis_derivation_identity → root_separation_integral_bounds
  descent_bound : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → root_separation_integral_bounds → descent_with_integral_bound
  irred : auxiliary_data_spectral_sl2_analytic → irreducibility_data → is_prime_variety
  existence_of_frame_main : auxiliary_data_spectral_sl2_analytic → irreducibility_data → local_ring_unit_property → valuation_reduction_lift
  derivation_implies_property : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_frame_implies_property
  bounded_degree_growth : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → local_ring_unit_property → bounded_degree_growth_ideal_saturation_main_theorems
  noetherian_prop : auxiliary_data_spectral_sl2_analytic → irreducibility_data → noetherian_property_ideal_saturation_main_theorems
  derivation_preserves_integral_2 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → noetherian_property_ideal_saturation_main_theorems → derivation_preserves_integral
  c_prime_is_valid : auxiliary_data_spectral_sl2_analytic → irreducibility_data → discrete_val_ring_membership → noetherian_property_ideal_saturation_main_theorems → derivation_preserves_integral → structure_differentiable_at_zero
  integral : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → local_ring_unit_property → structure_differentiable_at_zero → Integral
  eventual_homogeneous_representation_2 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → smooth_implies_integrally_closed_ideal_saturation_main_theorems_3 → ratio_subalgebra_smooth → Integral → eventual_homogeneous_representation
  nsmul_kernel_card_eq : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → bounded_degree_growth_ideal_saturation_main_theorems → eventual_homogeneous_representation → is_universal_admissible
  specialization_extension_property_valuation_independence_properties : auxiliary_data_spectral_sl2_analytic → irreducibility_data → residue_map_valuation_subring
  saturation_transfer : auxiliary_data_spectral_sl2_analytic → irreducibility_data → diophantine_approximation_transfer_ideal_saturation_main_theorems
  algebra_mv_polynomial_integral_closure_level_n : auxiliary_data_spectral_sl2_analytic → irreducibility_data → is_universal_admissible → residue_map_valuation_subring → diophantine_approximation_transfer_ideal_saturation_main_theorems → diophantine_to_algebraicity_implication
  auxiliary_bound_g_squared : auxiliary_data_spectral_sl2_analytic → irreducibility_data → valuation_bound_for_adjoin
  product : auxiliary_data_spectral_sl2_analytic → irreducibility_data → valuation_bound_for_adjoin → scalar_tower_divisibility
  root : auxiliary_data_spectral_sl2_analytic → irreducibility_data → local_solution_data_group_action_analytic_solution
  modified_energy_functional : auxiliary_data_spectral_sl2_analytic → irreducibility_data → is_prime_variety → valuation_reduction_lift → derivation_frame_implies_property → bounded_degree_growth_ideal_saturation_main_theorems → Integral → diophantine_to_algebraicity_implication → scalar_tower_divisibility → local_solution_data_group_action_analytic_solution → witt_vector_bound
  field_gen_discriminant : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition
  covering_basic_props : auxiliary_data_spectral_sl2_analytic → nonvanishing_density_property → derivation_extension_property_ideal_saturation_main_theorems
  nonvanishing_density : auxiliary_data_spectral_sl2_analytic → nonvanishing_density_property
  choose_subfamily : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality
  closure_chain : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → triviality_implies_triviality → inductive_norm_estimate
  finite_witness : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality → finite_witness_bound
  connected : auxiliary_data_spectral_sl2_analytic → preconnected_nonvanishing_set
  bounded : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → triviality_implies_triviality → preconnected_nonvanishing_set → measure_comparison_inequality → bounded_height_number_field_conditions
  locally_constant_from_closed_fibers : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → nonvanishing_density_property → abstract_proliferation_with_weight → abstract_proliferation_locally_constant
  line : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → nonvanishing_density_property → triviality_implies_triviality → abstract_proliferation_with_weight → main_theorems_and_valuation_conditions
  proliferation_weight_bound : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality → proliferation_implies_weight_bound
  scaling_pres_cond : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → triviality_implies_triviality → matrix_bound_from_derivative_estimate
  prop_f_hypothesis : auxiliary_data_spectral_sl2_analytic → inductive_norm_estimate → proliferation_from_polynomial_system
  proliferation_functoriality_2 : auxiliary_data_spectral_sl2_analytic → proliferation_functoriality
  finite_subalgebra : auxiliary_data_spectral_sl2_analytic → transcendence_prop_statement → witt_vector_bound → finite_set_extension_ideal_saturation_main_theorems → existence_of_auxiliary_solution → descent_with_homogeneity_and_generation → descent_with_nonvanishing → descent_with_bounded_growth → descent_with_integral_bound → derivation_extension_property_ideal_saturation_main_theorems → inductive_norm_estimate → bounded_height_number_field_conditions → finite_subalgebra_reduction
  valuation_membership : auxiliary_data_spectral_sl2_analytic → finite_set_extension_ideal_saturation_main_theorems → triviality_implies_triviality → abstract_proliferation_locally_constant → main_theorems_and_valuation_conditions → proliferation_implies_weight_bound → proliferation_functoriality → valuation_membership_over_complex
  map_polynomial_to_complex : auxiliary_data_spectral_sl2_analytic → extension_to_algebraically_closed
  valuation_mem_alg_closed : auxiliary_data_spectral_sl2_analytic → extension_to_algebraically_closed → proliferation_functoriality → valuation_membership_over_complex → valuation_membership_alg_closed
  opaque_structural_tower_condition : auxiliary_data_spectral_sl2_analytic → derivation_valuation_main → finite_subalgebra_reduction → finite_witness_bound → matrix_bound_from_derivative_estimate → proliferation_from_polynomial_system → valuation_membership_alg_closed → prop_abstract_diophantine_condition
  val_to_prop_map : auxiliary_data_spectral_sl2_analytic → prop_abstract_diophantine_condition → prop_algebraically_independent_condition
  valuation_descent : auxiliary_data_spectral_sl2_analytic → prop_descent_to_base_field
  valuation_transfer_3 : auxiliary_data_spectral_sl2_analytic → prop_algebraically_independent_condition → prop_descent_to_base_field → prop_valuation_transfer_condition
  ideal_valuation_transfer_condition_holds : auxiliary_data_spectral_sl2_analytic → prop_valuation_transfer_condition → prop_ideal_valuation_transfer_condition
  opaque_implication_from_hypothesis : auxiliary_data_spectral_sl2_analytic → valuation_transfer_main → derivation_height_bound_ideal_saturation_main_theorems
  present : auxiliary_data_spectral_sl2_analytic → specialization_height_bound_ideal_saturation_main_theorems
  height_reduction_2 : auxiliary_data_spectral_sl2_analytic → prop_valuation_transfer_condition → division_height_bound → main_height_reduction_statement
  valuation_implies_eval : auxiliary_data_spectral_sl2_analytic → valuation_property_implies_evaluation_property
  trivial_proposition_holds_integral_section_main : auxiliary_data_spectral_sl2_analytic → unit_scaling_matrix_integrality
  val_frame_to_bounded_denom : auxiliary_data_spectral_sl2_analytic → bounded_denominator_existence_ideal_saturation_main_theorems
  codimension_irreducible_component_dimension_3 : auxiliary_data_spectral_sl2_analytic → valuation_property_implies_evaluation_property → unit_scaling_matrix_integrality → bounded_denominator_existence_ideal_saturation_main_theorems → denominator_clearing_with_matrix
  val_to_ideal : auxiliary_data_spectral_sl2_analytic → ideal_divisibility_and_approximation
  valuation_to_reduction : auxiliary_data_spectral_sl2_analytic → ideal_divisibility_and_approximation → matrix_reduction_with_bounded_multiplier
  height_bound_field : auxiliary_data_spectral_sl2_analytic → height_bound_after_matrix_transformation
  reduce : auxiliary_data_spectral_sl2_analytic → denominator_clearing_with_matrix → matrix_reduction_with_bounded_multiplier → height_bound_after_matrix_transformation → galois_character_descend
  full_chain_implication_height_bound_implications : auxiliary_data_spectral_sl2_analytic → main_height_reduction_statement → galois_character_descend → ∀ a b, 0 < a → 0 < b → filtered_submodule_main_theorem a b

theorem construct_ring_data (f : derivation_frame_existence.main_axiom_structure) (x : derivation_frame_existence.auxiliary_prop_structure) (recursive_sequence_def : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound) (swap_flag : valuation_bound_with_derivations_derivation_frame_existence) (l : diophantine_framework) (m : main_axiom_structure)
    (t : stability_axiom_structure) : auxiliary_data_spectral_sl2_analytic :=
  have k := axioms_imply_main_context f l m
  have bounding_sequence := k.todiophantine_hypotheses
  have gg := m.fraction_ring_transfer_2 k
  have gl_integral_lift := m.h_invariance_props k (m.valuation_gl_invariance k) gg
  have pointwise_eq_of_set_family := m.implies_unimodular_subst k.matrix_substitution_polynomial f.lift
  have sl := m.covering_slice k.matrix_substitution_polynomial
  have mm := t.flat_implies_chain bounding_sequence
  have cl := t.closure k.field
  have fl := t.stable_form_prop k mm cl
  have addition_is_invariant := t.ratio bounding_sequence t.valuation_axiom_6 (t.constant bounding_sequence)
  have sf := t.unit_gl_preservation k (t.sep bounding_sequence t.valuation_axiom_6 mm addition_is_invariant
    (t.valuation_scalar_bound_3 bounding_sequence t.valuation_axiom_6 t.derive (t.fromSpecStalk_generic_is_dominant bounding_sequence) (t.witness_basis t.valuation_axiom_6))) cl fl
  have st := t.stab_u k fl sf (t.upper_unipotent_element k.matrix_substitution_polynomial) (t.normalized_weyl_element k.matrix_substitution_polynomial) (t.multiplicative_jordan_chevalley k.matrix_substitution_polynomial)
  have ta := t.quotient_property k f.valuation_facts gg (t.good_prime_chain bounding_sequence) m.finite_prime_ideal_witness
  have sz := t.growth_implies_bound k.matrix_substitution_polynomial f.valuation_facts
  ⟨k, l.cramer, l.construct_jacket_instance, l.unit_ratio_nonvanishing k.sat k.gen k.field l.cramer l.construct_jacket_instance, l.ideal_char_result k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.uniform_torsion_fixed_property_approximation_spec_factorization k.gen) l.linear_form_implies_saturation, m.nullstellensatz_exists k, m.nonvanishing_det k, m.valuation_gl_invariance k, gg, gl_integral_lift,
    m.tangent k (m.nonvanishing_det k), sl, m.base k f.derivation_axioms_2 pointwise_eq_of_set_family sl, m.consistent_selection_sum k (m.nullstellensatz_exists k) (m.valuation_gl_invariance k) pointwise_eq_of_set_family sl x.finite_cover_val_subring,
    m.analytic_extension_4 f.flow, m.extract_coefficient k, m.differentiable_function_lipschitz_bound recursive_sequence_def, m.eval_poly_ring_hom k.matrix_substitution_polynomial f.lift_to_QD f.height_bound_14 f.height_bound_expression_valuation_height_bounds_5, m.finite_prime_ideal_witness, t.valuation_axiom_6,
    mm, t.good_prime_chain bounding_sequence, t.derive, addition_is_invariant, t.witness_basis t.valuation_axiom_6, cl, fl, sf, t.stable_form_bound_2 k st (t.span_ideal_saturation k (m.nonvanishing_det k)),
    t.ideal_saturation k st, t.h_gl_entry_bound k.matrix_substitution_polynomial f.derivation_axioms_2 f.height_bound_expression_valuation_height_bounds_5 m.finite_prime_ideal_witness, ta, sz,
    t.global k f.valuation_facts f.height_bound_14 f.glue gl_integral_lift fl sf ta sz, swap_flag, f.derivation_axioms_2, f.E_element_sum_zero, f.flow, f.gram_det_props, x.finite_cover_val_subring,
    x.log_deriv_decomp, x.derivation_stabilizing_submodule, f.lift_to_QD, f.valuation_facts, f.height_bound_14, f.height_bound_expression_valuation_height_bounds_5, f.dualBasis f.reduced,
    f.reduce_to_single_pivot f.valuation_facts (f.dualBasis f.reduced) (f.traceDual f.valuation_facts) f.trace_bnd_implies_norm_bnd, f.h_bounded_degree_galois⟩

theorem deduce_main_conclusions (o : auxiliary_data_spectral_sl2_analytic) (u : irreducibility_data) (q : closure_axioms_structure) (special_repr_impl : transcendence_prop_statement) (coord_ratio_ext : coordinate_ratio_extension) (h_measure_comparison : measure_comparison_inequality)
    (h_prolif_weight : abstract_proliferation_with_weight) (h_derivation_valuation : derivation_valuation_main) : prop_valuation_transfer_condition ∧ prop_ideal_valuation_transfer_condition :=
  have ha_witness_2 := q.rings o
  have q_eval_6 := q.valuation_transfer_6 o
  have dvr_char_range := q.dvr_characterization_of_range o
  have h_q_apply_23 := q.h_subalgebra_smooth o
  have h_q_bound_3 := q.fraction_ring_smooth o
  have h_cone_finite_vanishing := q.cone_finite_set_vanishing o
  have h_witt_vector_3 := q.witt_vector_polynomial_construction o
  have q_applied_at_o_2 := q.local_ring_unit_property_2 o
  have patches_result := q.patches o q_eval_6 h_q_bound_3 h_witt_vector_3 q_applied_at_o_2 coord_ratio_ext
  have h_composed_4 := q.descent_field o h_cone_finite_vanishing
  have h_applied_31 := q.descent_nonvanishing o h_cone_finite_vanishing
  have h_composed_map := q.descent_growth_bound o h_cone_finite_vanishing
  have h_intro_var := q.option_eval_helper o
  have h_change_vars := q.change_of_variables_partition o
  have h_zero_monomial := q.null o
  have h_q_applied_3 := q.derivation_identity o h_intro_var
  have q_applied_2 := q.root_sep_bounds o h_change_vars h_zero_monomial h_q_applied_3
  have h_q_application_2 := q.descent_bound o h_cone_finite_vanishing q_applied_2
  have h_irred_2 := q.irred o u
  have frame_main_existence := q.existence_of_frame_main o u q_applied_at_o_2
  have h_q_apply_28 := q.derivation_implies_property o u
  have q_apply_8 := q.bounded_degree_growth o u h_witt_vector_3 q_applied_at_o_2
  have h_q_3 := q.noetherian_prop o u
  have h_quotient_apply_2 := q.derivation_preserves_integral_2 o u h_q_3
  have minimal_bound_result := q.c_prime_is_valid o u dvr_char_range h_q_3 h_quotient_apply_2
  have integral_result := q.integral o u h_witt_vector_3 q_applied_at_o_2 minimal_bound_result
  have q_applied_result := q.eventual_homogeneous_representation_2 o u q_eval_6 h_q_apply_23 integral_result
  have kernel_card_eq := q.nsmul_kernel_card_eq o u h_witt_vector_3 q_apply_8 q_applied_result
  have h_spec_ext := q.specialization_extension_property_valuation_independence_properties o u
  have term_nkjymb := q.saturation_transfer o u
  have h_integral_closure := q.algebra_mv_polynomial_integral_closure_level_n o u kernel_card_eq h_spec_ext term_nkjymb
  have h_aux_bound_3 := q.auxiliary_bound_g_squared o u
  have product_applied := q.product o u h_aux_bound_3
  have hRoot := q.root o u
  have h_defect_term_2 := q.modified_energy_functional o u h_irred_2 frame_main_existence h_q_apply_28 q_apply_8 integral_result h_integral_closure product_applied hRoot
  have h_q_apply_15 := q.field_gen_discriminant o
  have h_q_bound := q.covering_basic_props o (q.nonvanishing_density o)
  have h_q_apply_5 := q.nonvanishing_density o
  have h_triviality_inst := q.choose_subfamily o
  have q_applied_4 := q.closure_chain o h_q_apply_15 h_q_bound h_triviality_inst
  have h_q_apply_25 := q.finite_witness o h_triviality_inst
  have h_connected := q.connected o
  have h_aeval_nonvanish := q.bounded o h_q_apply_15 h_q_bound h_triviality_inst h_connected h_measure_comparison
  have h_locally_const := q.locally_constant_from_closed_fibers o h_q_apply_15 h_q_apply_5 h_prolif_weight
  have h_theta_diff_2 := q.line o h_q_apply_15 h_q_bound h_q_apply_5 h_triviality_inst h_prolif_weight
  have q_2 := q.proliferation_weight_bound o h_triviality_inst
  have h_q_apply_18 := q.scaling_pres_cond o h_q_apply_15 h_q_bound h_triviality_inst
  have h_q_apply_21 := q.prop_f_hypothesis o q_applied_4
  have h_q_apply_36 := q.proliferation_functoriality_2 o
  have q_field_apply := q.finite_subalgebra o special_repr_impl h_defect_term_2 ha_witness_2 patches_result h_composed_4 h_applied_31 h_composed_map h_q_application_2 h_q_bound q_applied_4 h_aeval_nonvanish
  have h_q_apply2 := q.valuation_membership o ha_witness_2 h_triviality_inst h_locally_const h_theta_diff_2 q_2 h_q_apply_36
  have h_map_complex := q.map_polynomial_to_complex o
  have h_q_apply_30 := q.valuation_mem_alg_closed o h_map_complex h_q_apply_36 h_q_apply2
  have h_tower_cond_3 := q.opaque_structural_tower_condition o h_derivation_valuation q_field_apply h_q_apply_25 h_q_apply_18 h_q_apply_21 h_q_apply_30
  have q_applied_17 := q.val_to_prop_map o h_tower_cond_3
  have h_q_applied_2 := q.valuation_descent o
  have h_q_applied_11 := q.valuation_transfer_3 o q_applied_17 h_q_applied_2
  have ideal_val_cond := q.ideal_valuation_transfer_condition_holds o h_q_applied_11
  ⟨h_q_applied_11, ideal_val_cond⟩

theorem derive_final_result (o : auxiliary_data_spectral_sl2_analytic) (q : closure_axioms_structure) (t : stability_axiom_structure) (h_q_applied_11 : prop_valuation_transfer_condition) (h_division_height_bound : division_height_bound) : computable_ideal_bound_two_params :=
  have h_q_composition := q.height_reduction_2 o h_q_applied_11 h_division_height_bound
  have q_o_bound := q.valuation_implies_eval o
  have h_integral_section := q.trivial_proposition_holds_integral_section_main o
  have q_applied_16 := q.val_frame_to_bounded_denom o
  have negative_inner_sum := q.codimension_irreducible_component_dimension_3 o q_o_bound h_integral_section q_applied_16
  have h_q_apply := q.val_to_ideal o
  have q_apply_6 := q.valuation_to_reduction o h_q_apply
  have term_tdweee := q.height_bound_field o
  have q_reduce_result := q.reduce o negative_inner_sum q_apply_6 term_tdweee
  have height_bound_implications_2 := q.full_chain_implication_height_bound_implications o h_q_composition q_reduce_result
  fun a b ha hb =>
    have h := t.explicit_height_bound_theorem o.todiophantine_full_statement_extends_hypotheses o.height_bound_14 o.h_invariance_props o.ideal_saturation o.global a b ha (height_bound_implications_2 a b ha hb)
    ⟨t.finite_set_covers_transformed_polynomials a b h, h⟩

end ideal_saturation_main_theorems
