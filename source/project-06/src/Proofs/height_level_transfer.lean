import Proofs.lift_induction_assembly
import Proofs.height_bound_statements

namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds iterated_99_composition Lift level_relation lift_chain_structure iterative_reduction_property log_height_bounds divisibility_cramer_rule)

def prop_level3_transfer : Prop := ∀ G G', level_relation 3 G G' → nonzero_reduction_uniform_bound G → main_bounding_property G'
def prop_level1_transfer_step : Prop := ∀ G G', level_relation 1 G G' → lift_chain_structure G algebraic_independence_bounding.size_bound_class.entropy_admissibility → lift_chain_structure G main_bounding_property → elimination_bound_property G'
def double_lift_direct_vanishing : Prop := ∀ G G', level_relation 2 G G' → iterative_reduction_property G → elimination_bound_property G → direct_vanishing_property G'
def prop_level1_transfer_alt : Prop := ∀ G G', level_relation 1 G G' → lift_chain_structure G algebraic_independence_bounding.size_bound_class.entropy_admissibility → lift_chain_structure G direct_vanishing_property → all_height_bounds_conjunction_parametrized_height_bounds_3 G'

structure structure_main_hypotheses_parametrized_height_bounds_3 : Prop where
  lift_scale_factor : degree_function_properties
  remainder : division_approximation_property_algebraic_number_theory_minkowski
  denominator : height_discriminant_bounds
  cancel : approximate_inverse_element
  derivative_of_minimal_polynomial : trace_integrality_multiplier
  fractional_ideal_from_ratios : scaling_bound_with_height_control
  fromSpecStalk_generic_is_dominant : existence_of_bounded_coefficients_number_field_height_approximation
  place : existence_of_auxiliary_elements
  choice : unit_group_approximation

open algebraic_independence_bounding.matrix_word_data in
theorem main_theorem_level3 (f : structure_main_hypotheses_parametrized_height_bounds_3) (iterated_exp_properties_hold : height_bound_implications.shift_invariance_bounds.combined_conclusion_height_bound_roth_theorem) (lifted_polynomial : auxiliary_decomposition_data_height_bound_specialization.ranked_field_data) (fixed : graded_valuation_witt_vectors.ode_fixed_point_lipschitz)
    (root_existence_lift_proposition : graded_valuation_witt_vectors.root_existence_lift) (clear : graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors) (h_congruence : height_bound_assembly.Witt_vector_congruence_transfer)
    (prime_opaque_property_holds : ∀ (p : ℕ) [Fact p.Prime], height_bound_implications.subalgebra_extension_existence.main_wit_existence_statement p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (height : log_height_bounds)
    (witt_vector_algebra_map : specialization_house_bound) (main_nonvanishing_estimate : lift_growth_nonvanishing) (rho_def : lift_implies_property_j)
    (input : conditional_lift_preserves_property_k_teichmuller_lift_construction_2) (construct_jacket_instance : witt_vector_root_bound) (trace : lift_preserves_teichmuller_lift_construction_2) (weights : companion_matrix_valuation)
    (base : valuation_growth_transfer) (bounded_coefficient_condition : lift_preserves_teichmuller_lift_construction_4) (witt_lift_plus_teichmuller : hensel_lift_degree_bounds) (taylor : iterate_growth_bound)
    (lift_implies_growth_bound : hilbert_nullstellensatz_growth) (family : iterate_growth_lower_bounds) (lift_poly_to_extended_vars : degree_bound_table_construction)
    (classes : polynomial_height_degree_bounds) (count : bounded_state_cardinality) (triple_from_pair : conditional_lift_preserves_property_b_teichmuller_lift_construction_2) (wide : lift_preserves_property_a_parametrized_height_bounds_3_2)
    (short : euclidean_embedding_lattice) (algebra : equal_sums_powers_main.theorem_chain_two_diophantine_approximation_main_5) (seq_elem : equal_sums_powers_main.lift_preserves_property_d_parametrized_height_bounds_3)
    (polynomial_bound_implies_main : polynomial_bound_with_size) (merge : equal_sums_powers_main.height_place_bounds) (submodule_derivative_comparison : equal_sums_powers_main.ideal_scaling_transfer)
    (lifts : equal_sums_powers_main.transfer_of_height_bound) (cover : equal_sums_powers_main.integrality_degree_monotone) (formula : equal_sums_powers_main.iterate_bound_monotonicity)
    (gate : lift_preserves_property_j_parametrized_height_bounds_3) : prop_level3_transfer := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have wi := h₀.lift_induction_step 0 fun _ h => wide f.lift_scale_factor _ _ h hc
  have al := h₀.lift_induction_step 0 fun _ h => algebra iterated_exp_properties_hold _ _ h
  have sp := h₀.lift_induction_step 0 fun _ h => witt_vector_algebra_map _ _ h
  have sh := h₀.lift_induction_step 0 fun _ h => short f.derivative_of_minimal_polynomial f.remainder _ _ h
  have st := h₀.lift_induction_step 1 fun _ h => seq_elem f.lift_scale_factor f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.lift_base_case fun _ h => construct_jacket_instance _ _ h
  have ws := h₁.lift_base_case fun _ h => weights _ _ h
  have el := h₁.lift_base_case fun _ h => lift_implies_growth_bound clear _ _ h
  have he := h₂.lift_induction_step 0 fun _ h => height _ _ h
  have G_i_w_is_eval := h₂.lift_induction_step 0 fun _ h => main_nonvanishing_estimate iterated_exp_properties_hold _ _ h
  have upper_half_digit := h₂.lift_induction_step 1 fun _ h => polynomial_bound_implies_main f.lift_scale_factor _ _ h (G_i_w_is_eval.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have membership_predicate_from_set_family := h₂.lift_induction_step 0 fun _ h => merge f.fractional_ideal_from_ratios f.fromSpecStalk_generic_is_dominant f.place _ _ h
  have cross_term_matrix := h₂.lift_induction_step 0 fun _ h => rho_def _ _ h
  have inner_product_form := h₂.lift_induction_step 0 fun _ h => input iterated_exp_properties_hold _ _ h (sp.at h₂ 0)
  have valuation_subalgebra_aeval := h₂.lift_induction_step 2 fun _ h =>
    submodule_derivative_comparison f.lift_scale_factor f.denominator _ _ h (upper_half_digit.at h₂ 2) (membership_predicate_from_set_family.at h₂ 2) (cross_term_matrix.at h₂ 2) (inner_product_form.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.lift_induction_step 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have mul_e2_eq_self := h₂.lift_induction_step 0 fun _ h => base _ _ h
  have fd := h₂.lift_induction_step 1 fun _ h => bounded_coefficient_condition lifted_polynomial _ _ h (tr.at h₂ 1)
  have pf := h₂.lift_induction_step 3 fun _ h => cover f.lift_scale_factor lifts _ _ h (ws.at h₂ 3) (mul_e2_eq_self.at h₂ 3) (fd.at h₂ 3) (valuation_subalgebra_aeval.at h₂ 3)
  have relation_monotone_zero_level := h₂.lift_induction_step 0 fun _ h => witt_lift_plus_teichmuller fixed root_existence_lift_proposition _ _ h
  have ta := h₂.lift_induction_step 1 fun _ h => taylor clear _ _ h (relation_monotone_zero_level.at h₂ 1)
  have fa := h₂.lift_induction_step 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.lift_induction_step 0 fun _ h => lift_poly_to_extended_vars _ _ h
  have cc := h₂.lift_induction_step 0 fun _ h => classes _ _ h
  have cn := h₂.lift_induction_step 0 fun _ h => count _ _ h
  have box_projection_property := h₂.lift_induction_step 1 fun _ h => triple_from_pair h_congruence prime_opaque_property_holds _ _ h (un.at h₂ 1)
  have cf := h₂.lift_induction_step 4 fun _ h => formula f.lift_scale_factor _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.lift_induction_step 5 fun _ h => gate f.lift_scale_factor f.choice _ _ h (box_projection_property.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open algebraic_independence_bounding.Field in
theorem main_theorem_level1_step (f_is_additive : properties_algebraic_number_theory_minkowski) (lift_scale_factor : degree_function_properties) (dual : dual_exists) (pm_map_sigma_mul_G_identity : derivation_logarithmic_matrix.existence_dual_derivations)
    (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (h_ext_2 : derivation_logarithmic_matrix.integrality_from_wronskian_ratio) (minor : derivation_logarithmic_matrix.wronskian_nonvanishing_projection)
    (std_index_map : integral_over_ideal.matrix_permutation_nonsingular_polynomial_eliminability_3) (free : integral_over_ideal.ideal_preservation_property) (covers : integral_over_ideal.valuation_transfer_property_polynomial_eliminability)
    (identities : integral_over_ideal.valuation_structure_transfer_polynomial_eliminability_3) (compare : height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence) (height : log_height_bounds)
    (tangent : divisibility_cramer_rule) (lift : cramer_derivation_jacobian) (etale : jacobian_determinant_nonvanishing) (trivial_field_data : field_lift_preservation)
    (basis : field_jacobian_from_base) (point : valuation_growth_extension) (bounded_degree_polynomial_representation_height_integrality_etal : growth_bound_valuation_helpers) (deriv : transcendence_basis_growth_transfer)
    (generator : polynomial_ball_containment) (exchange : derivation_wronskian_growth) (tree : field_permutation_to_basis)
    (model : growth_bound_polynomial) (choice : field_prop_implication_to) (root : valuation_ring_hom_properties_2) (contraction : field_prop_combined_lift_preservation_2)
    (gate : equal_sums_powers_main.field_prop_lift_preserves_field_extension_transfer_7) (relation : equal_sums_powers_main.lift_preserves_field_properties_extended) (step : equal_sums_powers_main.lift_preserves_field_property_alt) : prop_level1_transfer_step := by
  intro G G' hG (la : lift_chain_structure G^[99 ^ 0] _) (entropy_bound_m : lift_chain_structure G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.lift_induction_step 0 fun _ h => height _ _ h
  have ta := h₀.lift_induction_step 0 fun _ h => tangent _ _ h
  have proper_subgroup_existence := h₀.lift_induction_step 0 fun _ h => trivial_field_data dual lift etale _ _ h (la.at h₀ 0)
  have proj_omega_action := h₀.lift_induction_step 0 fun _ h => point _ _ h (la.at h₀ 0)
  have residue_ring_hom_residue_ring_homomorphism := h₀.lift_induction_step 1 fun _ h => bounded_degree_polynomial_representation_height_integrality_etal _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.lift_induction_step 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.lift_induction_step 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.lift_induction_step 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have deg_lex_monomial_order := h₀.lift_induction_step 1 fun _ h =>
    model free covers identities (tree std_index_map) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.lift_induction_step 2 fun _ h => gate lift_scale_factor _ _ h (la.at h₀ 2) (deg_lex_monomial_order.at h₀ 2) (entropy_bound_m.at h₀ 2)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.lift_induction_step 1 fun _ h =>
    contraction (choice pm_map_sigma_mul_G_identity ext) h_ext_2 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (first_coord_increases.at h₀ 1)
  have sr := h₀.lift_induction_step 3 fun _ h => relation f_is_additive compare _ _ h (la.at h₀ 3) (residue_ring_hom_residue_ring_homomorphism.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.lift_induction_step 4 fun _ h => step f_is_additive (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (proper_subgroup_existence.at h₀ 4) (proj_omega_action.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem opaque_conclusion_parametrized_height_bounds_3 (f_is_additive : properties_algebraic_number_theory_minkowski) (main_bound_on_absolute_value : algebraic_independence_bounding.growth_hierarchy_axioms_algebraic_independence_bounding) (level : graph_property_transfer_growth_bounds_diophantine) (final : relation_one_preserves_parametrized_height_bounds_3_3) :
    double_lift_direct_vanishing := fun G _ h next step =>
  final f_is_additive _ _ ((main_bound_on_absolute_value G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level f_is_additive G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem tertiary_main_theorem (f_is_additive : properties_algebraic_number_theory_minkowski) (dual : dual_exists) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (le : height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2)
    (euler : height_bound_system.vanishing_on_nonbranch) (sum : height_bound_specialization.product_absolute_values) (count : height_bound_specialization.bad_place_height_formula)
    (height : log_height_bounds) (tangent : divisibility_cramer_rule) (point : algebraic_independence_bounding.Field.valuation_growth_extension)
    (bounded_degree_polynomial_representation_height_integrality_etal : algebraic_independence_bounding.Field.growth_bound_valuation_helpers) (option_eval_helper : algebraic_independence_bounding.height_bound_implication_chain.implication_chain_step_3)
    (homogenize_degree_d : algebraic_independence_bounding.height_bound_implication_chain.implication_chain_step_4) (zero : algebraic_independence_bounding.height_bound_implication_chain.implication_chain_step_9) (triple_from_pair : algebraic_independence_bounding.height_bound_implication_chain.implication_chain_step_10_height_bound_implication_chain_2)
    (main_bound_on_absolute_value : algebraic_independence_bounding.height_bound_implication_chain.implication_chain_step_13_height_bound_implication_chain_2) (frames : size_growth_condition) (quot : implication_chain_step_2) (normal : lifted_growth_finrank)
    (iterated_derivation_evaluation : bounded_height_lift) (eval_sum_or_single : implication_chain_step_7) (exists_derivations_with_range_and_nonvanishing_conditions : lift_valuation_inequality) (field : lift_valuation_bound)
    (lift_height_transfer : height_ratio_growth_bounds) (dominance_via_pointwise_bounds : property_implies_bound) : prop_level1_transfer_alt := by
  intro G G' hG (la : lift_chain_structure G^[99 ^ 0] _) (fin_function_fin_equiv_combinatorics : lift_chain_structure G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.lift_induction_step 0 fun _ h => height _ _ h
  have ta := h₀.lift_induction_step 0 fun _ h => tangent _ _ h
  have proj_omega_action := h₀.lift_induction_step 0 fun _ h => point _ _ h (la.at h₀ 0)
  have residue_ring_hom_residue_ring_homomorphism := h₀.lift_induction_step 1 fun _ h => bounded_degree_polynomial_representation_height_integrality_etal _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.lift_induction_step 1 fun _ h => frames f_is_additive le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (fin_function_fin_equiv_combinatorics.at h₀ 1)
  have neg_j_times_tau := h₀.lift_induction_step 2 fun _ h => quot f_is_additive _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.lift_induction_step 0 fun _ h => option_eval_helper _ _ h
  have ho := h₀.lift_induction_step 0 fun _ h => homogenize_degree_d _ _ h
  have nb := h₀.lift_induction_step 3 fun _ h => normal f_is_additive euler _ _ h (neg_j_times_tau.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.lift_induction_step 4 fun _ h => iterated_derivation_evaluation f_is_additive _ _ h (nb.at h₀ 4)
  have cartan_element_bracket_action := h₀.lift_induction_step 3 fun _ h => eval_sum_or_single f_is_additive _ _ h (neg_j_times_tau.at h₀ 3)
  have nz := h₀.lift_induction_step 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have paired_weight_bracket_h_e_op_o := h₀.lift_induction_step 1 fun _ h => triple_from_pair _ _ h (nz.at h₀ 1)
  have hy := h₀.lift_induction_step 5 fun _ h => exists_derivations_with_range_and_nonvanishing_conditions f_is_additive _ _ h (paired_weight_bracket_h_e_op_o.at h₀ 5) (ga.at h₀ 5)
  have d_dx2 := h₀.lift_induction_step 2 fun _ h => field f_is_additive _ _ h (la.at h₀ 2) (residue_ring_hom_residue_ring_homomorphism.at h₀ 2) (fr.at h₀ 2)
  have span_2 := h₀.lift_induction_step 0 fun _ h => main_bound_on_absolute_value _ _ h (la.at h₀ 0)
  have prime_divisor_valuation_one := h₀.lift_induction_step 3 fun _ h =>
    lift_height_transfer f_is_additive sum count _ _ h (la.at h₀ 3) (proj_omega_action.at h₀ 3) (span_2.at h₀ 3) (d_dx2.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (cartan_element_bracket_action.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    dominance_via_pointwise_bounds dual ext _ ((prime_divisor_valuation_one.next h₀) _ hG.2)⟩

theorem main_tower_goodness_from_single_lift (f_is_additive : properties_algebraic_number_theory_minkowski) (main_bound_on_absolute_value : algebraic_independence_bounding.growth_hierarchy_axioms_algebraic_independence_bounding) (base : tower_bound_monotonicity) (next : algebraic_independence_bounding.main_implication_short)
    (size : algebraic_independence_bounding.triple_lift_preserves_all_properties) (gate : prop_level3_transfer) (step : prop_level1_transfer_step) (reduce_to_single_pivot : double_lift_direct_vanishing) (extend_nnreal_function : prop_level1_transfer_alt) {B : ℕ → ℕ}
    (bound_with_fin_indices : nonzero_reduction_uniform_bound B) : all_height_bounds_conjunction_parametrized_height_bounds_3 (tower_iterate B) := by
  obtain ⟨h₀, hc⟩ := base f_is_additive B bound_with_fin_indices
  unfold tower_iterate
  generalize tower_base_function B = G at h₀ hc
  have up : ∀ i j, level_relation i G (iterated_99_composition^[i + j] G) := (main_bound_on_absolute_value _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (main_bound_on_absolute_value _ ih).2.2.1
  have mid : ∀ i j, level_relation j (iterated_99_composition^[i] G) (iterated_99_composition^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : elimination_bound_property (iterated_99_composition^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : iterative_reduction_property (iterated_99_composition^[4] G) := next _ _ ((main_bound_on_absolute_value _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact extend_nnreal_function _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => reduce_to_single_pivot _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
