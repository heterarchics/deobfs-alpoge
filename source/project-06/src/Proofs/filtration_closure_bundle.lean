import Proofs.sieve_bilinear_implication_chain
import Proofs.sieve_height_bounds
import Proofs.filtration_step_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice flow_update separates_points_by_algebra_maps)

theorem filtration_step_properties_main (h_dependency_structure : implies_filtration_step_properties) (ref : implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms) (good : existence_of_good_prime) (energy_vector : group_action_distance_bound_sieve_bilinear_intersection_axioms_2) (top : filtration_bound_F)
    (power_param : filtration_bound_composed) (small : filtration_scaled_bound) (upper_set : filtration_weighted_bound_sieve_bilinear_intersection_axioms) (shear_map : filtration_distance_bound_sieve_bilinear_intersection_axioms) (sieve_swap_invariance : filtration_multiplicative_existence_sieve_bilinear_intersection_axioms) :
    filtration_lattice_element_existence_sieve_bilinear_intersection_axioms := by
  intro A n ι _ _ K dep τ hK sh triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, norm_monotone_divisibility, clean⟩ := good K dep τ hK.num sh R triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨height_max_height_cardinality_instances, mv, refinement_with_imaginary_part_condition, off⟩ := sieve_swap_invariance K dep τ hK.num sh R q m hq
  have r := h_dependency_structure K dep τ hK.num sh
  refine ⟨⟨q, R.scaled_y0 q m, R.F, weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ, fun l => m * threshold_count K τ l, mv, hq.le,
    ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, R.transcendence_basis, fun α => ⟨(r.kind.2 α ▸ (r.size (lift_to_extended_index K dep τ α)).1 :), (r.size _).2⟩, height_max_height_cardinality_instances, refinement_with_imaginary_part_condition, fun z hz => (off z hz).2,
    (energy_vector K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, power_param K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, norm_monotone_divisibility, fun ω hω hτ => ⟨R.scaled_y0_plus_theta q m ω, ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1,
    upper_set K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shear_map K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure full_closure_structure_bundle : Prop where
  embedding_bounds_implies_sieve_2 : embedding_bounds_implies_sieve
  height_submultiplicative_main : height_submultiplicative_alias
  transfer : lift_preservation_implies_sieve
  quad_form_bound : quadratic_form_bound_alias
  embedding_exists_alias_2 : embedding_exists_alias
  approx_implies_alias : approximation_implies_structure_alias
  carry_property_2 : carry_property_alias
  doubling_alias : doubling_property_alias
  prop_chain : prop_chain_a_sieve_bilinear_intersection_axioms
  prop_chain_b_sieve : prop_chain_b_sieve_bilinear_intersection_axioms
  prop_chain_c_sieve : prop_chain_c_sieve_bilinear_intersection_axioms
  prop_chain_4 : prop_chain_d_sieve_bilinear_intersection_axioms
  prop_chain_e_2 : prop_chain_e
  orbit_dist_bound : orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_2
  symmetry_extension_under_all_properties : implication_chain_to_sieve_bilinear_intersection_axioms_2
  implication_chain_2 : implication_chain_to_sieve_bilinear_intersection_axioms_3
  midpoint : bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2
  implication_chain_four : implication_chain_to_sieve_bilinear_intersection_axioms_4
  midpoint_dist_bound : midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_2
  dyadic_partition_bound_2 : dyadic_partition_bound_alias
  embedding_bounds_existence : condition_i_embedding_bounds_to_existence

theorem main_existence_with_arithmetic_and_extension_data (arith : ∃ A : adelic_structure, frobenius_map_preserves_rank A) (extend : main_existence_proposition_main_estimates_and_descent) (f_is_additive : box_twist_holds_for_2000) (h_prime_splitting_finite : prime_splitting_finiteness)
    (good_basis_exists_for_number_field : good_basis_exists) (minkowski_level : main_existence_statement_algebraic_number_theory_minkowski_2) (level : sieving_existence_algebraic_number_theory_minkowski) (full_closure_structure_instance_construction : full_closure_structure_bundle)
    (st : hypothesis_bundle) : bounded_estimate_prop := by
  have embedding_bounds_implies_sieve_2 : is_sieve := full_closure_structure_instance_construction.embedding_bounds_implies_sieve_2 h_prime_splitting_finite
  have height_submultiplicative_main : height_log_max_one_inequalities := full_closure_structure_instance_construction.height_submultiplicative_main
  have transfer : transcendence_height_bounds := full_closure_structure_instance_construction.transfer embedding_bounds_implies_sieve_2
  have quad_form_bound : quadratic_form_bound_sieve_bilinear_intersection_axioms := full_closure_structure_instance_construction.quad_form_bound
  have embedding_exists_alias_2 : embedding_exists := full_closure_structure_instance_construction.embedding_exists_alias_2
  have approx_implies_alias : approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3 := full_closure_structure_instance_construction.approx_implies_alias
  have carry_property_2 : carry_property := full_closure_structure_instance_construction.carry_property_2
  have doubling_alias : doubling_property := full_closure_structure_instance_construction.doubling_alias
  have prop_chain : density_prime_property_implications := full_closure_structure_instance_construction.prop_chain embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2
  have prop_chain_b_sieve : base_case_nonnegativity := full_closure_structure_instance_construction.prop_chain_b_sieve embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2 approx_implies_alias
  have prop_chain_c_sieve : injective_reduction_existence := full_closure_structure_instance_construction.prop_chain_c_sieve embedding_bounds_implies_sieve_2 height_submultiplicative_main
  have prop_chain_4 : amalgamation_step := full_closure_structure_instance_construction.prop_chain_4 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_chain_c_sieve
  have prop_chain_e_2 : representability_holds := full_closure_structure_instance_construction.prop_chain_e_2 embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2
  have orbit_dist_bound : orbit_distance_bound := full_closure_structure_instance_construction.orbit_dist_bound
  have symmetry_extension_under_all_properties : symmetry_extension_2 := full_closure_structure_instance_construction.symmetry_extension_under_all_properties embedding_bounds_implies_sieve_2 transfer orbit_dist_bound
  have implication_chain_2 : iterative_bound := full_closure_structure_instance_construction.implication_chain_2 transfer symmetry_extension_under_all_properties
  have midpoint : distance_squared_lower_bounds := full_closure_structure_instance_construction.midpoint
  have implication_chain_four : sum_stability_property := full_closure_structure_instance_construction.implication_chain_four embedding_exists_alias_2 approx_implies_alias
  have midpoint_dist_bound : midpoint_distance_bound_sieve_bilinear_intersection_axioms := full_closure_structure_instance_construction.midpoint_dist_bound
  have dyadic_partition_bound_2 : dyadic_partition_bound := full_closure_structure_instance_construction.dyadic_partition_bound_2
  have embedding_bounds_existence : existence_of_over := full_closure_structure_instance_construction.embedding_bounds_existence h_prime_splitting_finite
  have finish : auxiliary_bounds_derived_inequalities := st.finish embedding_bounds_implies_sieve_2 quad_form_bound embedding_exists_alias_2 approx_implies_alias
  have implication_chain_6 : lift_axioms := st.implication_chain_6 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias carry_property_2 finish
  have sieve_axioms_step7 : growth_sequence_moments := st.sieve_axioms_step7 embedding_bounds_implies_sieve_2 transfer carry_property_2 implication_chain_four finish
  have hypothesis_chain : lattice_weighted_bounds := st.hypothesis_chain embedding_bounds_implies_sieve_2 height_submultiplicative_main embedding_exists_alias_2 approx_implies_alias carry_property_2 prop_chain_c_sieve midpoint_dist_bound finish
  have sieve_axiom_implication : lift_elimination_step := st.sieve_axiom_implication embedding_bounds_implies_sieve_2 quad_form_bound embedding_exists_alias_2 approx_implies_alias carry_property_2 prop_chain_b_sieve finish
  have h_implication : lift_log_shift_step := st.h_implication embedding_bounds_implies_sieve_2 approx_implies_alias carry_property_2 doubling_alias finish
  have hyp_pair_simple : all_fields_have_bounded_basis := st.hyp_pair_simple good_basis_exists_for_number_field
  have monomial_ordering_and_counting_main_result : monomial_ordering_and_counting := st.monomial_ordering_and_counting_main_result
  have hyp_pair_cond : matrix_transform_preserves_sieve_sum := st.hyp_pair_cond monomial_ordering_and_counting_main_result
  have swapAt : unit_scaling_and_swap_invariance := st.swapAt embedding_exists_alias_2 monomial_ordering_and_counting_main_result
  have hypothesis_triple : sieve_condition_holds := st.hypothesis_triple embedding_exists_alias_2 monomial_ordering_and_counting_main_result
  have lattice_reduction_to_quasi_translation : sum_type_lift_extension := st.lattice_reduction_to_quasi_translation carry_property_2
  have hypothesis_triple_3_2 : existence_of_covering_element_main_estimates_and_descent := st.hypothesis_triple_3_2 embedding_bounds_implies_sieve_2 prop_chain_4 monomial_ordering_and_counting_main_result
  have h_chain_3 : prime_selection_with_approximation := st.h_chain_3 embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias carry_property_2 prop_chain quad_form_bound swapAt hypothesis_triple_3_2
  have hypothesis_single_2_2 : distance_bound_via_decomposition_main_estimates_and_descent_2 := st.hypothesis_single_2_2
  have dioph_approx_params : shift_by_integer_preserves_lift := st.dioph_approx_params embedding_bounds_implies_sieve_2 height_submultiplicative_main embedding_exists_alias_2 approx_implies_alias carry_property_2 prop_chain
    quad_form_bound midpoint_dist_bound finish monomial_ordering_and_counting_main_result hypothesis_triple hypothesis_triple_3_2 h_chain_3 hypothesis_single_2_2
  have condition_a_2 : swap_order_preserves_lift := st.condition_a_2 embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias carry_property_2 prop_chain quad_form_bound finish
    monomial_ordering_and_counting_main_result swapAt hypothesis_triple_3_2 h_chain_3 hypothesis_single_2_2
  have h_condition_b : lift_closure_properties := st.h_condition_b embedding_bounds_implies_sieve_2 approx_implies_alias carry_property_2 finish implication_chain_6 sieve_axioms_step7 monomial_ordering_and_counting_main_result hyp_pair_cond
  have condition_c_estimates : decrease_order_preserves_lift := st.condition_c_estimates height_submultiplicative_main implication_chain_6 sieve_axiom_implication monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation condition_a_2 h_condition_b
  have main_estimates_descent : single_index_lift_combination := st.main_estimates_descent implication_chain_6 sieve_axioms_step7 hypothesis_chain sieve_axiom_implication h_implication
  have condition_e_descent : base_case_from_iterated_lift := st.condition_e_descent implication_chain_6 main_estimates_descent
  have condition_f_2 : subset_lift_on_grid := st.condition_f_2 implication_chain_6 monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation dioph_approx_params h_condition_b
  have condition_g_2 : full_grid_lift := st.condition_g_2 condition_f_2 condition_c_estimates h_condition_b
  have h_condition_2 : main_inductive_bound_property_main_estimates_and_descent := st.h_condition_2 height_submultiplicative_main monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation condition_a_2 condition_c_estimates condition_g_2
    h_condition_b
  have key_implies_structure_holds : all_kernels_are_good := st.key_implies_structure_holds transfer
  have prop_d_main_chain : all_carry_structures_hold := st.prop_d_main_chain embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2 approx_implies_alias prop_chain_e_2 key_implies_structure_holds
  have prop_e_bilinear : all_frame_structures_hold := st.prop_e_bilinear
  have prop_f_sieve_bilinear : injective_reindexing_preserves_approximation := st.prop_f_sieve_bilinear embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_d_main_chain prop_e_bilinear
  have implies_approximation : weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms := st.implies_approximation prop_d_main_chain prop_e_bilinear
  have h_sieve_axioms : main_approximation_existence_statement := st.h_sieve_axioms carry_property_2
  have prop_i_approx_dist : approximation_distance_and_norm_bounds := st.prop_i_approx_dist embedding_bounds_implies_sieve_2 quad_form_bound approx_implies_alias prop_chain key_implies_structure_holds
  have prop_j_implies_local_approx : approximation_relation_basic_properties := st.prop_j_implies_local_approx
  have prop_k_axiom : approximation_with_degree_bound := st.prop_k_axiom embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias prop_chain_b_sieve prop_e_bilinear
  have group_action_extension : group_action_extension_of_approximation_sieve_bilinear_intersection_axioms := st.group_action_extension embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias prop_chain_4
  have prop_implies_approx_bound : separation_implies_approximation_existence := st.prop_implies_approx_bound embedding_bounds_implies_sieve_2 height_submultiplicative_main prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist group_action_extension
  have prop_n_doubling_approx : doubling_approximation_via_group_element := st.prop_n_doubling_approx embedding_bounds_implies_sieve_2 transfer approx_implies_alias implication_chain_four key_implies_structure_holds
  have power_two_le_n : decomposition_data_entropy_decomposition_determinant := st.power_two_le_n key_implies_structure_holds prop_d_main_chain h_sieve_axioms prop_i_approx_dist prop_n_doubling_approx
  have upperBound : height_bound_with_logarithmic_terms := st.upperBound
  have two_t_t2_pow_t : bilinear_form_bound_with_group_action := st.two_t_t2_pow_t
  have filtration_from_base : implies_filtration_step_properties := st.filtration_from_base
  have weight_compat_step : implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms := st.weight_compat_step filtration_from_base
  have weight_bound_from_filtration : implies_weight_bound_properties_sieve_bilinear_intersection_axioms := st.weight_bound_from_filtration quad_form_bound filtration_from_base
  have existence_from_bounds : main_existence_of_approximation_sieve_bilinear_intersection_axioms := st.existence_from_bounds quad_form_bound filtration_from_base weight_bound_from_filtration
  have nonempty_filtration : implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms := st.nonempty_filtration filtration_from_base prop_k_axiom prop_f_sieve_bilinear power_two_le_n
  have opaque_main_result_2 : existence_of_good_prime := st.opaque_main_result_2 embedding_bounds_implies_sieve_2 transfer filtration_from_base key_implies_structure_holds prop_implies_approx_bound
  have local_bound_propagation_2 : local_bound_propagation := st.local_bound_propagation_2 filtration_from_base prop_j_implies_local_approx
  have implication_g_prop : group_action_distance_bound_sieve_bilinear_intersection_axioms_2 := st.implication_g_prop filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation_2
  have implication_h : near_identity_condition_sieve_bilinear_intersection_axioms := st.implication_h embedding_bounds_implies_sieve_2 filtration_from_base weight_compat_step h_sieve_axioms
  have logarithmic_height_inequality_diophantine_approximation_main_5 : logarithmic_height_inequality_sieve_bilinear_intersection_axioms := st.logarithmic_height_inequality_diophantine_approximation_main_5 midpoint weight_bound_from_filtration
  have j_prop : main_filtration_bound_sieve_bilinear_intersection_axioms := st.j_prop implication_g_prop logarithmic_height_inequality_diophantine_approximation_main_5
  have implication_k_prop : filtration_bound_F := st.implication_k_prop prop_chain_e_2 implication_chain_2 key_implies_structure_holds implication_g_prop implication_h j_prop
  have implication_l : filtration_bound_composed := st.implication_l filtration_from_base weight_bound_from_filtration existence_from_bounds prop_f_sieve_bilinear h_sieve_axioms prop_i_approx_dist
  have h_implication_m : filtration_scaled_bound := st.h_implication_m filtration_from_base weight_compat_step h_sieve_axioms implication_g_prop
  have implication_n_prop : filtration_weighted_bound_sieve_bilinear_intersection_axioms := st.implication_n_prop filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist
  have chain_a_prop : filtration_distance_bound_sieve_bilinear_intersection_axioms := st.chain_a_prop filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist
  have chain_two_2 : filtration_multiplicative_existence_sieve_bilinear_intersection_axioms := st.chain_two_2 filtration_from_base weight_compat_step h_sieve_axioms
  have abc_implies_d : basic_evaluation_property := st.abc_implies_d embedding_exists_alias_2 prop_e_bilinear
  have implication_chain_d : main_inequality_bound_sieve_bilinear_intersection_axioms := st.implication_chain_d prop_chain_e_2 filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain h_sieve_axioms prop_i_approx_dist
  have chain_2_field : integer_step_existence_sieve_bilinear_intersection_axioms := st.chain_2_field prop_chain_e_2 key_implies_structure_holds prop_d_main_chain
  have implication_chain_f_main_implication_chain_2 : nonempty_solution_set_sieve_bilinear_intersection_axioms := st.implication_chain_f_main_implication_chain_2 filtration_from_base weight_bound_from_filtration prop_k_axiom prop_d_main_chain h_sieve_axioms prop_i_approx_dist key_implies_structure_holds chain_2_field
  have implication_chain_g_main_implication_chain_2 : approximation_step_property_sieve_bilinear_intersection_axioms := st.implication_chain_g_main_implication_chain_2 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias key_implies_structure_holds
  have hypothesis_c : lattice_operations_closure := st.hypothesis_c embedding_bounds_implies_sieve_2
  have chain_2 : finite_evaluation_and_pair_bound := st.chain_2 embedding_bounds_implies_sieve_2 filtration_from_base h_sieve_axioms hypothesis_c
  have implication_chain_j : witness_construction_property_sieve_bilinear_intersection_axioms := st.implication_chain_j prop_d_main_chain prop_e_bilinear implies_approximation implication_chain_g_main_implication_chain_2 hypothesis_c
  have chain_k : evaluated_witness_bound := st.chain_k embedding_bounds_implies_sieve_2 abc_implies_d chain_2 implication_chain_j
  have chain_two : vanishing_coefficient_bound := st.chain_two prop_chain_e_2 key_implies_structure_holds prop_d_main_chain chain_k upperBound
  have corner : step_approximation_property_sieve_bilinear_intersection_axioms := st.corner quad_form_bound filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist
  have implication_chain_n : evaluation_bound_holds := st.implication_chain_n prop_chain_e_2 key_implies_structure_holds prop_e_bilinear chain_k
  have chain_implication : evaluation_lower_bound_holds := st.chain_implication prop_e_bilinear chain_2 implication_chain_j
  have congruence : bilinear_bound_holds := st.congruence height_submultiplicative_main key_implies_structure_holds prop_d_main_chain prop_e_bilinear implies_approximation group_action_extension implication_chain_d
    implication_chain_g_main_implication_chain_2 chain_2 implication_chain_j
  have liouville : Liouville := st.liouville filtration_from_base prop_d_main_chain prop_e_bilinear implies_approximation h_sieve_axioms prop_i_approx_dist two_t_t2_pow_t
    chain_k chain_two corner
  have reduction : reduction_map_structure := st.reduction embedding_bounds_implies_sieve_2 height_submultiplicative_main filtration_from_base h_sieve_axioms chain_2 implication_chain_j
  have simple_implication : bounded_coefficient_list_exists := st.simple_implication
  have simple_implication_b : factorization_exists := st.simple_implication_b
  have triple_impl_cond : evaluation_preservation := st.triple_impl_cond height_submultiplicative_main simple_implication
  have implication_hyp_b : matrix_unit_factorization := st.implication_hyp_b prop_e_bilinear
  have h_implication_chain_3 : filtration_lattice_element_existence_sieve_bilinear_intersection_axioms := filtration_step_properties_main filtration_from_base nonempty_filtration opaque_main_result_2 implication_g_prop implication_k_prop implication_l
    h_implication_m implication_n_prop chain_a_prop chain_two_2
  have long_implication : cubic_bound_implication := st.long_implication simple_implication simple_implication_b implication_hyp_b h_implication_chain_3 implication_chain_f_main_implication_chain_2
    implication_chain_n chain_implication congruence liouville reduction triple_impl_cond
  have trivial_condition_2 : main_existence_statement_main_estimates_and_descent := st.trivial_condition_2
  have simple_imp_c : grid_bound_statement := st.simple_imp_c dyadic_partition_bound_2
  have prop_a_implies_b_chain : parameter_bounds_statement := st.prop_a_implies_b_chain
  have condition_i_2 : base_construction_statement := st.condition_i_2 prop_a_implies_b_chain
  have cond_l_prop : grid_base_property := st.cond_l_prop h_prime_splitting_finite simple_imp_c prop_a_implies_b_chain
  have h_chain_prop : property_statement_main_estimates_and_descent_2 := st.h_chain_prop prop_a_implies_b_chain condition_i_2 cond_l_prop condition_e_descent
  have condition_m_prop : extended_object_property := st.condition_m_prop height_submultiplicative_main prop_a_implies_b_chain
  have cond_n_prop : properties_statement := st.cond_n_prop embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias implication_chain_6 h_condition_2 prop_a_implies_b_chain condition_i_2
    cond_l_prop h_chain_prop
  intro F _ _ T s m J hyp one left_kernel_of_one_minus_eps
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempty_of_type_A A₀
  obtain ⟨B, dg, invariant_2⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.ultrafilter_data.parameter_size_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := trivial_condition_2 F T.n m J n0 nm left_kernel_of_one_minus_eps
  obtain ⟨G⟩ := minkowski_level F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := hyp_pair_simple F
  obtain ⟨s₁, s₂⟩ := simple_imp_c F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, sigma_tendsto_at_top, sizes, -, ξ, cont⟩ := level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : masking_structure := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, normalized_valuation_ratio_core_diophantine_approximation⟩ := embedding_bounds_existence (A := A) S₀ ξ (f_is_additive A) (S₀.kappa_nonneg.trans num.sum_lo_sq_times.2.1) cont
  have pre : sieve_data_structure_main_implication_chain_2 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω := ⟨par, num, sigma_tendsto_at_top, normalized_valuation_ratio_core_diophantine_approximation, sizes, invariant_2⟩
  exact long_implication (A := A) T (extended_object S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨condition_m_prop pre, (cond_n_prop pre).1, (cond_n_prop pre).2⟩ hyp one rfl tol

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
