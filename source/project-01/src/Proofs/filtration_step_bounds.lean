import Proofs.bounded_set_implication_chain
import Proofs.bound_growth_evaluation
import Proofs.gaussian_moment_pi_bound
import Proofs.mass_distribution_step_fn
import Proofs.structure_preserving_limits

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)

theorem filtration_step_properties_main (h_dependency_structure : implies_filtration_step_properties) (ref : implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms) (good : existence_of_good_prime) (lattice_span : group_action_distance_bound_sieve_bilinear_intersection_axioms_2) (top : filtration_bound_F)
    (modified_energy_functional : filtration_bound_composed) (small : filtration_scaled_bound) (upper_set : filtration_weighted_bound_sieve_bilinear_intersection_axioms) (shear_map : filtration_distance_bound_sieve_bilinear_intersection_axioms) (existence_of_bilinear_forms : filtration_multiplicative_existence_sieve_bilinear_intersection_axioms) :
    filtration_lattice_element_existence_sieve_bilinear_intersection_axioms := by
  intro A d n ι _ _ K dep τ hK sh triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, norm_monotone_divisibility, clean⟩ := good K dep τ hK sh R triangle_inequality_preserved_by_linear_functional M hc hM hM'
  obtain ⟨max_valuation, mv, refinement_with_imaginary_part_condition, off⟩ := existence_of_bilinear_forms K dep τ hK.num sh R q m hq
  have r := h_dependency_structure K dep τ hK.num sh
  have distance_p1X_2L : ∀ β, (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) (β, true) + K.growth_rate_param ≤ (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) (β, false) := fun β => by
    have e := r.weight_formula β _ (r.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
    have left_kernel_of_one_minus_eps : 0 ≤ K.J := le_trans (by positivity) hK.num.U36_one_plus_U_bound
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * K.L := by unfold growth_data_sorting_network_permutation_bounds.L; positivity
    change K.growth_rate_param + K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.fst_2 β)))
    linarith [hK.num.root_in_subfield.2.2.2.1]
  refine ⟨⟨q, R.scaled_y0 q m, R.F, weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ, fun l => m * threshold_count K τ l, mv, hq.mem,
    ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, R.transcendence_basis, fun α => r.size _, distance_p1X_2L, max_valuation, refinement_with_imaginary_part_condition, fun z hz => (off z hz).2,
    (lattice_span K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, modified_energy_functional K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, norm_monotone_divisibility, fun ω hω hτ => ⟨R.scaled_y0_plus_theta q m ω, ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1,
    upper_set K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shear_map K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem tolerance_bound_conclusion (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_valuation_extension_main_theorems) {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {S : chain_threshold_structure d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth} (pre : exterior_clifford_module_structure S b C J t (100 * m ^ 3)) (hyp : local_field_graph_evaluation.valid_induction_hypothesis T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' J := by
  have prop_a_implies_b_chain : parameter_bounds_statement := st.prop_a_implies_b_chain trivial_opaque_structure_instance
  have prop_a_implies_bc : conclusion_first_component := st.prop_a_implies_bc trivial_opaque_structure_instance prop_a_implies_b_chain
  have h_impl_chain_2 : conclusion_second_component := st.h_impl_chain_2 trivial_opaque_structure_instance prop_a_implies_b_chain prop_a_implies_bc
  have prop_a_implies_b_c_e_2 : conclusion_third_component := st.prop_a_implies_b_c_e_2 trivial_opaque_structure_instance prop_a_implies_b_chain prop_a_implies_bc
  have prop_a_implies_b_c_f_chain_2_3 : conclusion_fourth_component := st.prop_a_implies_b_c_f_chain_2_3 trivial_opaque_structure_instance prop_a_implies_b_chain prop_a_implies_bc
  have key_implies_structure_holds : all_kernels_are_good := st.key_implies_structure_holds trivial_opaque_structure_instance
  have prop_d_main_chain : all_carry_structures_hold := st.prop_d_main_chain trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_implies_approximation : existence_of_approximation_with_transfer := st.prop_a_implies_approximation trivial_opaque_structure_instance
  have prop_i_approx_dist : approximation_distance_and_norm_bounds := st.prop_i_approx_dist trivial_opaque_structure_instance key_implies_structure_holds
  have prop_a_transfer_map : existence_of_transfer_map_for_top_bot := st.prop_a_transfer_map trivial_opaque_structure_instance
  have prop_a_implies_approximation_invariance_2 : approximation_invariance_under_transform := st.prop_a_implies_approximation_invariance_2 trivial_opaque_structure_instance
  have implies_approximation : weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms := st.implies_approximation trivial_opaque_structure_instance prop_a_implies_approximation_invariance_2
  have prop_j_implies_local_approx : approximation_relation_basic_properties := st.prop_j_implies_local_approx trivial_opaque_structure_instance
  have prop_implies_approx_bound : separation_implies_approximation_existence := st.prop_implies_approx_bound trivial_opaque_structure_instance prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have upperBound : height_bound_with_logarithmic_terms := st.upperBound trivial_opaque_structure_instance
  have two_t_t2_pow_t : bilinear_form_bound_with_group_action := st.two_t_t2_pow_t trivial_opaque_structure_instance
  have filtration_from_base : implies_filtration_step_properties := st.filtration_from_base trivial_opaque_structure_instance
  have weight_compat_step : implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms := st.weight_compat_step trivial_opaque_structure_instance filtration_from_base
  have weight_bound_from_filtration : implies_weight_bound_properties_sieve_bilinear_intersection_axioms := st.weight_bound_from_filtration trivial_opaque_structure_instance filtration_from_base
  have existence_from_bounds : main_existence_of_approximation_sieve_bilinear_intersection_axioms := st.existence_from_bounds trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration
  have nonempty_filtration : implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms := st.nonempty_filtration trivial_opaque_structure_instance filtration_from_base prop_d_main_chain
  have opaque_main_result_4 : existence_of_good_prime := st.opaque_main_result_4 trivial_opaque_structure_instance filtration_from_base key_implies_structure_holds prop_implies_approx_bound
  have local_bound_propagation_2 : local_bound_propagation := st.local_bound_propagation_2 trivial_opaque_structure_instance filtration_from_base prop_j_implies_local_approx
  have implication_g_prop : group_action_distance_bound_sieve_bilinear_intersection_axioms_2 := st.implication_g_prop trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation_2
  have implication_h : near_identity_condition_sieve_bilinear_intersection_axioms := st.implication_h trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_implies_approximation
  have j_prop : main_filtration_bound_sieve_bilinear_intersection_axioms := st.j_prop trivial_opaque_structure_instance implication_g_prop
  have implication_k_prop : filtration_bound_F := st.implication_k_prop trivial_opaque_structure_instance key_implies_structure_holds implication_g_prop implication_h j_prop
  have implication_l : filtration_bound_composed := st.implication_l trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration existence_from_bounds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have h_implication_m : filtration_scaled_bound := st.h_implication_m trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map implication_g_prop
  have implication_n_prop : filtration_weighted_bound_sieve_bilinear_intersection_axioms := st.implication_n_prop trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_a_prop : filtration_distance_bound_sieve_bilinear_intersection_axioms := st.chain_a_prop trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_a_implies_approximation_invariance_2
  have chain_two_2 : filtration_multiplicative_existence_sieve_bilinear_intersection_axioms := st.chain_two_2 trivial_opaque_structure_instance filtration_from_base weight_compat_step prop_a_transfer_map
  have hypothesis_a_2 : localization_shift_property := st.hypothesis_a_2 trivial_opaque_structure_instance
  have implication_hyp_b : matrix_unit_factorization := st.implication_hyp_b trivial_opaque_structure_instance
  have abc_implies_d : basic_evaluation_property := st.abc_implies_d trivial_opaque_structure_instance implication_hyp_b
  have implication_chain_d : main_inequality_bound_sieve_bilinear_intersection_axioms := st.implication_chain_d trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have chain_2_field : integer_step_existence_sieve_bilinear_intersection_axioms := st.chain_2_field trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain
  have implication_chain_f_main_implication_chain_2 : nonempty_solution_set_sieve_bilinear_intersection_axioms := st.implication_chain_f_main_implication_chain_2 trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist key_implies_structure_holds chain_2_field
  have implication_chain_g_main_implication_chain_2 : approximation_step_property_sieve_bilinear_intersection_axioms := st.implication_chain_g_main_implication_chain_2 trivial_opaque_structure_instance weight_bound_from_filtration key_implies_structure_holds implication_hyp_b
  have hypothesis_c : lattice_operations_closure := st.hypothesis_c trivial_opaque_structure_instance
  have chain_2 : finite_evaluation_and_pair_bound := st.chain_2 trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation hypothesis_c
  have implication_chain_j : witness_construction_property_sieve_bilinear_intersection_axioms := st.implication_chain_j trivial_opaque_structure_instance prop_d_main_chain implies_approximation implication_chain_g_main_implication_chain_2 hypothesis_c
  have chain_k : evaluated_witness_bound := st.chain_k trivial_opaque_structure_instance abc_implies_d chain_2 implication_chain_j
  have chain_two : vanishing_coefficient_bound := st.chain_two trivial_opaque_structure_instance key_implies_structure_holds prop_d_main_chain chain_k upperBound
  have corner : step_approximation_property_sieve_bilinear_intersection_axioms := st.corner trivial_opaque_structure_instance filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  have implication_chain_n : evaluation_bound_holds := st.implication_chain_n trivial_opaque_structure_instance key_implies_structure_holds hypothesis_a_2 chain_k
  have chain_implication : evaluation_lower_bound_holds := st.chain_implication trivial_opaque_structure_instance chain_2 implication_chain_j
  have congruence : bilinear_bound_holds := st.congruence trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain implies_approximation implication_chain_d implication_chain_g_main_implication_chain_2 chain_2 implication_chain_j
  have liouville : Liouville := st.liouville trivial_opaque_structure_instance filtration_from_base prop_d_main_chain implies_approximation prop_a_implies_approximation prop_i_approx_dist two_t_t2_pow_t chain_k chain_two corner
  have reduction : reduction_map_structure := st.reduction trivial_opaque_structure_instance filtration_from_base prop_a_implies_approximation chain_2 implication_chain_j
  have simple_implication : bounded_coefficient_list_exists := st.simple_implication trivial_opaque_structure_instance
  have simple_implication_b : factorization_exists := st.simple_implication_b trivial_opaque_structure_instance
  have triple_impl_cond : evaluation_preservation := st.triple_impl_cond trivial_opaque_structure_instance simple_implication simple_implication_b
  have h_implication_chain_4 : filtration_lattice_element_existence_sieve_bilinear_intersection_axioms := filtration_step_properties_main filtration_from_base nonempty_filtration opaque_main_result_4 implication_g_prop implication_k_prop implication_l
    h_implication_m implication_n_prop chain_a_prop chain_two_2
  have long_implication : cubic_bound_implication := st.long_implication trivial_opaque_structure_instance simple_implication simple_implication_b implication_hyp_b h_implication_chain_4 implication_chain_f_main_implication_chain_2 implication_chain_n chain_implication congruence liouville reduction triple_impl_cond
  exact long_implication T (extended_object S b J t (100 * m ^ 3)) s m Q' ⟨prop_a_implies_bc _ _ _ _ _ _ pre, h_impl_chain_2 _ _ _ _ _ _ pre,
    prop_a_implies_b_c_e_2 _ _ _ _ _ _ pre, prop_a_implies_b_c_f_chain_2_3 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem parameter_size_bounds {T : problem_data} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} (hyp : local_field_graph_evaluation.valid_induction_hypothesis T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have implication_chain_14 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem model_dependent_conclusion_from_hypotheses (model : exists_presentation_x) (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_valuation_extension_main_theorems) : local_field_graph_evaluation.bound_growth_property tower_double_exp_approximation_framework := by
  obtain ⟨equiv_fin_to_finsupp⟩ := model
  obtain ⟨A⟩ := opaque_nonempty_from_m equiv_fin_to_finsupp
  obtain ⟨d⟩ := nonempty_of_type_A A
  intro T s m wf tau hk hA he hN hmN J left_kernel_of_one_minus_eps
  have hyp : local_field_graph_evaluation.valid_induction_hypothesis T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, h_size_bound_8⟩ := parameter_size_bounds hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.opaque_growth_bound_property trivial_opaque_structure_instance T.n m J nm left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, equivalence_implies_property_transfer, tag_of, -⟩ := trivial_opaque_structure_instance.construct_triple_from_structure
  obtain ⟨W, rfl, -⟩ := equivalence_implies_property_transfer d 2000 2000 (gaussian_moment_pi_bound.divisibility_at_2000 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.simple_imp_c trivial_opaque_structure_instance T.n W.b W.C _ W.c₀ W.J W.t W.h_growth_conditions_2 hQ h_size_bound_8 t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := tag_of W _ s₁ s₂
  exact tolerance_bound_conclusion trivial_opaque_structure_instance st ⟨num, c₀ ▸ W.h_growth_conditions_2, hQ, n0, h_size_bound_8, t₂, sizes⟩ hyp t₃

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
