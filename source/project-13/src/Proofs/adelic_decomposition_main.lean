import Proofs.sieve_structured_set
import Proofs.sieve_bilinear_implication
import Proofs.sieve_embedding_height_aliases
import Proofs.parameter_size_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

theorem decomposition_main_theorem (h_dependency_structure : decomposition_structure_exists) (ref : decomposition_nonempty_under_std) (good : degree_approximation_bounds)
    (energy_vector : lipschitz_group_action_bound) (top : sqrt_two_power_inequality)
    (power_param : holds_main_estimates_and_descent_4) (small : holds_main_estimates_and_descent_5) (upper_set : holds_for_zero_one_weights) (shear_map : log_q_distance_bound_main_estimates_and_descent)
    (sieve_swap_invariance : tau_J_bounds_and_integer_map) :
    existence_of_approximant_main_estimates_and_descent := by
  intro A n ι _ _ K dep τ hK sh triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, norm_monotone_divisibility, clean⟩ := good K dep τ hK.num sh R triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨height_max_height_cardinality_instances, mv, refinement_with_imaginary_part_condition, off⟩ := sieve_swap_invariance K dep τ hK.num sh R q m hq
  have r := h_dependency_structure K dep τ hK.num sh
  refine ⟨⟨q, R.scaled_y0 q m, R.F, S_bound K dep ∘ pair_def K dep τ, fun l => m * threshold_count K τ l, mv, hq.le,
    ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, R.transcendence_basis, fun α => ⟨(r.kind.2 α ▸ (r.size (pair_def K dep τ α)).1 :),
        (r.size _).2⟩, height_max_height_cardinality_instances, refinement_with_imaginary_part_condition, fun z hz => (off z hz).2,
    (energy_vector K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        power_param K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, norm_monotone_divisibility, fun ω hω hτ =>
        ⟨R.step_matrix_sub q m ω, ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1,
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
  carry_property : carry_property_alias
  doubling_alias : doubling_property_alias
  prop_chain : prop_chain_a_sieve_bilinear_intersection_axioms
  prop_chain_b_sieve : prop_chain_b_sieve_bilinear_intersection_axioms
  prop_chain_c_sieve : prop_chain_c_sieve_bilinear_intersection_axioms
  prop_chain_2 : prop_chain_d_sieve_bilinear_intersection_axioms
  prop_chain_e_2 : prop_chain_e
  orbit_dist_bound : orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_2
  symmetric_set_action_bound_from_four_hypotheses : implication_chain_to_sieve_bilinear_intersection_axioms_2
  implication_chain_2 : implication_chain_to_sieve_bilinear_intersection_axioms_3
  midpoint : bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2
  implication_chain_four : implication_chain_to_sieve_bilinear_intersection_axioms_4
  midpoint_dist_bound : midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_2
  dyadic_partition_bound : dyadic_partition_bound_alias
  embedding_bounds_existence : implication_prop_sieve_bilinear_intersection_axioms

theorem adelic_structure_main_theorem (arith : ∃ A : adelic_structure, frobenius_map_preserves_rank A) (extend : existence_of_good_bound_main_estimates_and_descent)
    (f_is_additive : box_twist_holds_for_2000) (h_prime_splitting_finite : prime_splitting_finiteness)
    (good_basis_exists_instance : good_basis_exists) (minkowski_level : main_existence_statement_algebraic_number_theory_minkowski_2)
    (level : structured_set_existence_statement) (full_closure_structure_instance_construction : full_closure_structure_bundle)
    (st : birational_geometry_bundle_main_estimates_and_descent) : number_field_bound_prop := by
  have embedding_bounds_implies_sieve_2 : is_sieve := full_closure_structure_instance_construction.embedding_bounds_implies_sieve_2 h_prime_splitting_finite
  have height_submultiplicative_main : height_log_max_one_inequalities := full_closure_structure_instance_construction.height_submultiplicative_main
  have transfer : transcendence_height_bounds := full_closure_structure_instance_construction.transfer embedding_bounds_implies_sieve_2
  have quad_form_bound : wasserstein_metric_inequalities := full_closure_structure_instance_construction.quad_form_bound
  have embedding_exists_alias_2 : matrix_update_approximation := full_closure_structure_instance_construction.embedding_exists_alias_2
  have approx_implies_alias : reduction_implies_step_structure := full_closure_structure_instance_construction.approx_implies_alias
  have carry_property : field_update_discrepancy := full_closure_structure_instance_construction.carry_property
  have doubling_alias : shifted_summation_bound := full_closure_structure_instance_construction.doubling_alias
  have prop_chain : density_prime_property_implications := full_closure_structure_instance_construction.prop_chain embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2
  have prop_chain_b_sieve : base_case_nonnegativity := full_closure_structure_instance_construction.prop_chain_b_sieve embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2 approx_implies_alias
  have prop_chain_c_sieve : modular_injectivity_and_distance := full_closure_structure_instance_construction.prop_chain_c_sieve embedding_bounds_implies_sieve_2 height_submultiplicative_main
  have prop_chain_2 : top_bot_combination_bound := full_closure_structure_instance_construction.prop_chain_2 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_chain_c_sieve
  have prop_chain_e_2 : has_representative_structure := full_closure_structure_instance_construction.prop_chain_e_2 embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2
  have orbit_dist_bound : group_action_independence := full_closure_structure_instance_construction.orbit_dist_bound
  have symmetric_set_action_bound_from_four_hypotheses : symmetric_set_action_bound := full_closure_structure_instance_construction.symmetric_set_action_bound_from_four_hypotheses embedding_bounds_implies_sieve_2 transfer orbit_dist_bound
  have implication_chain_2 : sup_norm_shift_bounds := full_closure_structure_instance_construction.implication_chain_2 transfer symmetric_set_action_bound_from_four_hypotheses
  have midpoint : distance_squared_lower_bounds := full_closure_structure_instance_construction.midpoint
  have implication_chain_four : coprime_weight_combination := full_closure_structure_instance_construction.implication_chain_four embedding_exists_alias_2 approx_implies_alias
  have midpoint_dist_bound : katet_midpoint_distance_bound := full_closure_structure_instance_construction.midpoint_dist_bound
  have dyadic_partition_bound : recursive_finset_cardinality_interval_bound := full_closure_structure_instance_construction.dyadic_partition_bound
  have embedding_bounds_existence : over_existence_statement := full_closure_structure_instance_construction.embedding_bounds_existence h_prime_splitting_finite
  have finish : lift_approximation_transfer := st.finish embedding_bounds_implies_sieve_2 quad_form_bound embedding_exists_alias_2 approx_implies_alias
  have implication_chain_6 : lift_basic_properties := st.implication_chain_6 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias carry_property finish
  have sieve_axioms_step7 : growth_sequence_moments := st.sieve_axioms_step7 embedding_bounds_implies_sieve_2 transfer carry_property implication_chain_four finish
  have hypothesis_chain : lattice_weighted_bounds := st.hypothesis_chain embedding_bounds_implies_sieve_2 height_submultiplicative_main embedding_exists_alias_2 approx_implies_alias carry_property prop_chain_c_sieve
      midpoint_dist_bound finish
  have sieve_axiom_implication : lift_elimination := st.sieve_axiom_implication embedding_bounds_implies_sieve_2 quad_form_bound embedding_exists_alias_2 approx_implies_alias carry_property
      prop_chain_b_sieve finish
  have h_implication : scaled_valuation_sum_type := st.h_implication embedding_bounds_implies_sieve_2 approx_implies_alias carry_property doubling_alias finish
  have hyp_pair_simple : all_fields_have_bounded_basis := st.hyp_pair_simple good_basis_exists_instance
  have monomial_ordering_and_counting_main_result : combinatorial_ordering_statement := st.monomial_ordering_and_counting_main_result
  have hyp_pair_cond : matrix_invariance_main_estimates_and_descent := st.hyp_pair_cond monomial_ordering_and_counting_main_result
  have swapAt : weight_swap_invariance := st.swapAt embedding_exists_alias_2 monomial_ordering_and_counting_main_result
  have hypothesis_triple : gram_construction := st.hypothesis_triple embedding_exists_alias_2 monomial_ordering_and_counting_main_result
  have lattice_reduction_to_quasi_translation : lift_gluing_bound := st.lattice_reduction_to_quasi_translation carry_property
  have hypothesis_triple_3_2 : large_lift_construction := st.hypothesis_triple_3_2 embedding_bounds_implies_sieve_2 prop_chain_2 monomial_ordering_and_counting_main_result
  have h_chain_3 : prime_selection_bound := st.h_chain_3 embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias carry_property prop_chain quad_form_bound
      swapAt hypothesis_triple_3_2
  have hypothesis_single_2_2 : height_decomposition_bound_main_estimates_and_descent := st.hypothesis_single_2_2
  have dioph_approx_params : lattice_step_insertion := st.dioph_approx_params embedding_bounds_implies_sieve_2 height_submultiplicative_main embedding_exists_alias_2 approx_implies_alias carry_property
      prop_chain
    quad_form_bound midpoint_dist_bound finish monomial_ordering_and_counting_main_result hypothesis_triple hypothesis_triple_3_2 h_chain_3 hypothesis_single_2_2
  have condition_a : lattice_swap_step := st.condition_a embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias carry_property prop_chain
      quad_form_bound finish
    monomial_ordering_and_counting_main_result swapAt hypothesis_triple_3_2 h_chain_3 hypothesis_single_2_2
  have h_condition_b : lattice_master_property := st.h_condition_b embedding_bounds_implies_sieve_2 approx_implies_alias carry_property finish implication_chain_6 sieve_axioms_step7
      monomial_ordering_and_counting_main_result hyp_pair_cond
  have condition_c_estimates : lattice_offset_reduction := st.condition_c_estimates height_submultiplicative_main implication_chain_6 sieve_axiom_implication monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation
      condition_a h_condition_b
  have main_estimates_descent : lift_single_coordinate_bound := st.main_estimates_descent implication_chain_6 sieve_axioms_step7 hypothesis_chain sieve_axiom_implication h_implication
  have condition_e_descent : base_case_from_iterated_bound := st.condition_e_descent implication_chain_6 main_estimates_descent
  have condition_f_2 : lattice_subset_sum_bound := st.condition_f_2 implication_chain_6 monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation dioph_approx_params h_condition_b
  have condition_g_2 : lattice_empty_subset_bound := st.condition_g_2 condition_f_2 condition_c_estimates h_condition_b
  have h_condition : lattice_constant_weight_bound := st.h_condition height_submultiplicative_main monomial_ordering_and_counting_main_result lattice_reduction_to_quasi_translation condition_a condition_c_estimates
      condition_g_2
    h_condition_b
  have key_implies_structure_holds : all_kernels_are_good := st.key_implies_structure_holds transfer
  have prop_d_main_chain : witt_relation_holds_for_all := st.prop_d_main_chain embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2 approx_implies_alias prop_chain_e_2 key_implies_structure_holds
  have prop_e_bilinear : scaled_phase_map_valuation_shift := st.prop_e_bilinear
  have prop_f_sieve_bilinear : pullback_homogeneity_preservation := st.prop_f_sieve_bilinear embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_d_main_chain prop_e_bilinear
  have implies_approximation : weight_substitution_preserves_approximation_main_estimates_and_descent := st.implies_approximation prop_d_main_chain prop_e_bilinear
  have h_sieve_axioms : exponential_pi_parameter_bounds := st.h_sieve_axioms carry_property
  have prop_i_approx_dist : approximation_stability_and_error_bounds := st.prop_i_approx_dist embedding_bounds_implies_sieve_2 quad_form_bound approx_implies_alias prop_chain key_implies_structure_holds
  have prop_j_implies_local_approx : approximation_relation_algebraic_properties := st.prop_j_implies_local_approx
  have prop_k_axiom : existence_of_approximation_with_degree_bound := st.prop_k_axiom embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias prop_chain_b_sieve prop_e_bilinear
  have group_action_extension : sqrt_product_mu_bounds := st.group_action_extension embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias prop_chain_2
  have prop_implies_approx_bound : prime_power_approximation_existence := st.prop_implies_approx_bound embedding_bounds_implies_sieve_2 height_submultiplicative_main prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist group_action_extension
  have prop_n_doubling_approx : bilinear_extension_sum_injection_lemmas := st.prop_n_doubling_approx embedding_bounds_implies_sieve_2 transfer approx_implies_alias implication_chain_four key_implies_structure_holds
  have power_two_le_n : decomposition_data_entropy_decomposition_determinant := st.power_two_le_n key_implies_structure_holds prop_d_main_chain h_sieve_axioms prop_i_approx_dist prop_n_doubling_approx
  have upperBound : height_inequality_for_lattice_points := st.upperBound
  have two_t_t2_pow_t : bilinear_form_bound_via_lattice_data := st.two_t_t2_pow_t
  have filtration_from_base : decomposition_structure_exists := st.filtration_from_base
  have weight_compat_step : log_polynomial_estimate := st.weight_compat_step filtration_from_base
  have weight_bound_from_filtration : decomposition_weight_bounds_exist := st.weight_bound_from_filtration quad_form_bound filtration_from_base
  have existence_from_bounds : decomposition_weighted_approximation := st.existence_from_bounds quad_form_bound filtration_from_base weight_bound_from_filtration
  have nonempty_filtration : decomposition_nonempty_under_std := st.nonempty_filtration filtration_from_base prop_k_axiom prop_f_sieve_bilinear power_two_le_n
  have opaque_main_result : degree_approximation_bounds := st.opaque_main_result embedding_bounds_implies_sieve_2 transfer filtration_from_base key_implies_structure_holds prop_implies_approx_bound
  have local_bound_propagation : iterated_update_truncated_sums := st.local_bound_propagation filtration_from_base prop_j_implies_local_approx
  have implication_g_prop : lipschitz_group_action_bound := st.implication_g_prop filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist
      prop_j_implies_local_approx local_bound_propagation
  have implication_h : prime_unit_zmod_and_sigma_equiv := st.implication_h embedding_bounds_implies_sieve_2 filtration_from_base weight_compat_step h_sieve_axioms
  have logarithmic_height_inequality_diophantine_approximation_main_5 : cardinality_iterate_bounds := st.logarithmic_height_inequality_diophantine_approximation_main_5 midpoint weight_bound_from_filtration
  have j_prop : s_function_inequality := st.j_prop implication_g_prop logarithmic_height_inequality_diophantine_approximation_main_5
  have implication_k_prop : sqrt_two_power_inequality := st.implication_k_prop prop_chain_e_2 implication_chain_2 key_implies_structure_holds implication_g_prop implication_h
      j_prop
  have implication_l : holds_main_estimates_and_descent_4 := st.implication_l filtration_from_base weight_bound_from_filtration existence_from_bounds prop_f_sieve_bilinear h_sieve_axioms prop_i_approx_dist
  have h_implication_m : holds_main_estimates_and_descent_5 := st.h_implication_m filtration_from_base weight_compat_step h_sieve_axioms implication_g_prop
  have implication_n_prop : holds_for_zero_one_weights := st.implication_n_prop filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist
  have chain_a_prop : log_q_distance_bound_main_estimates_and_descent := st.chain_a_prop filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist
  have chain_two_2 : tau_J_bounds_and_integer_map := st.chain_two_2 filtration_from_base weight_compat_step h_sieve_axioms
  have abc_implies_d : basic_evaluation_property := st.abc_implies_d embedding_exists_alias_2 prop_e_bilinear
  have implication_chain_d : main_inequality_bound_sieve_bilinear_intersection_axioms := st.implication_chain_d prop_chain_e_2 filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain
      h_sieve_axioms prop_i_approx_dist
  have chain_2_field : integer_step_existence_sieve_bilinear_intersection_axioms := st.chain_2_field prop_chain_e_2 key_implies_structure_holds prop_d_main_chain
  have implication_chain_f_main_implication_chain_2 : nonempty_solution_set_sieve_bilinear_intersection_axioms := st.implication_chain_f_main_implication_chain_2 filtration_from_base weight_bound_from_filtration prop_k_axiom prop_d_main_chain h_sieve_axioms prop_i_approx_dist key_implies_structure_holds
      chain_2_field
  have implication_chain_g_main_implication_chain_2 : approximation_step_property_sieve_bilinear_intersection_axioms := st.implication_chain_g_main_implication_chain_2 embedding_bounds_implies_sieve_2 embedding_exists_alias_2 approx_implies_alias key_implies_structure_holds
  have hypothesis_c : lattice_operations_closure := st.hypothesis_c embedding_bounds_implies_sieve_2
  have chain_2 : finite_evaluation_and_pair_bound := st.chain_2 embedding_bounds_implies_sieve_2 filtration_from_base h_sieve_axioms hypothesis_c
  have implication_chain_j : witness_construction_property_sieve_bilinear_intersection_axioms := st.implication_chain_j prop_d_main_chain prop_e_bilinear implies_approximation implication_chain_g_main_implication_chain_2 hypothesis_c
  have chain_k : evaluated_witness_bound := st.chain_k embedding_bounds_implies_sieve_2 abc_implies_d chain_2 implication_chain_j
  have chain_two : vanishing_coefficient_bound := st.chain_two prop_chain_e_2 key_implies_structure_holds prop_d_main_chain chain_k upperBound
  have corner : pair_withbot := st.corner quad_form_bound filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist
  have implication_chain_n : evaluation_bound_holds := st.implication_chain_n prop_chain_e_2 key_implies_structure_holds prop_e_bilinear chain_k
  have chain_implication : evaluation_lower_bound_holds := st.chain_implication prop_e_bilinear chain_2 implication_chain_j
  have congruence : bilinear_bound_holds := st.congruence height_submultiplicative_main key_implies_structure_holds prop_d_main_chain prop_e_bilinear implies_approximation group_action_extension
      implication_chain_d
    implication_chain_g_main_implication_chain_2 chain_2 implication_chain_j
  have liouville : Liouville := st.liouville filtration_from_base prop_d_main_chain prop_e_bilinear implies_approximation h_sieve_axioms prop_i_approx_dist
      two_t_t2_pow_t
    chain_k chain_two corner
  have reduction : reduction_map_structure := st.reduction embedding_bounds_implies_sieve_2 height_submultiplicative_main filtration_from_base h_sieve_axioms chain_2
      implication_chain_j
  have simple_implication : bounded_coefficient_list_exists := st.simple_implication
  have simple_implication_b : valuation_exp_bounds_2 := st.simple_implication_b
  have triple_impl_cond : evaluation_preservation := st.triple_impl_cond height_submultiplicative_main simple_implication
  have implication_hyp_b : matrix_unit_factorization := st.implication_hyp_b prop_e_bilinear
  have h_implication_chain_3 : existence_of_approximant_main_estimates_and_descent := decomposition_main_theorem filtration_from_base nonempty_filtration opaque_main_result implication_g_prop
      implication_k_prop implication_l
    h_implication_m implication_n_prop chain_a_prop chain_two_2
  have long_implication : cubic_bound_implication := st.long_implication simple_implication simple_implication_b implication_hyp_b h_implication_chain_3
      implication_chain_f_main_implication_chain_2
    implication_chain_n chain_implication congruence liouville reduction triple_impl_cond
  have trivial_condition_2 : main_existence_statement_main_estimates_and_descent := st.trivial_condition_2
  have simple_imp_c : exponent_set_bound_prop := st.simple_imp_c dyadic_partition_bound
  have prop_a_implies_b_chain : main_size_bounds_prop := st.prop_a_implies_b_chain
  have condition_i_2 : auxiliary_tuple_lattice_parameters_property := st.condition_i_2 prop_a_implies_b_chain
  have cond_l_prop : base_property_on_exponent_set := st.cond_l_prop h_prime_splitting_finite simple_imp_c prop_a_implies_b_chain
  have h_chain_prop : main_predicate_with_bound := st.h_chain_prop prop_a_implies_b_chain condition_i_2 cond_l_prop condition_e_descent
  have condition_m_prop : twentieth_root_decomposition := st.condition_m_prop height_submultiplicative_main prop_a_implies_b_chain
  have cond_n_prop : sieve_conclusion_properties := st.cond_n_prop embedding_bounds_implies_sieve_2 height_submultiplicative_main approx_implies_alias implication_chain_6 h_condition prop_a_implies_b_chain
      condition_i_2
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
  obtain ⟨S₀, num, lam_ge_100, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : masking_structure := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, normalized_valuation_ratio_core_diophantine_approximation⟩ := embedding_bounds_existence (A := A) S₀ ξ (f_is_additive A) (S₀.kappa_nonneg.trans num.sum_lo_sq_times.2.1) cont
  have pre : main_hypothesis_structure_main_estimates_and_descent_3 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, lam_ge_100, normalized_valuation_ratio_core_diophantine_approximation, sizes, invariant_2⟩
  exact long_implication (A := A) T (main_object_construction S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨condition_m_prop pre, (cond_n_prop pre).1, (cond_n_prop pre).2⟩ hyp one rfl tol

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
