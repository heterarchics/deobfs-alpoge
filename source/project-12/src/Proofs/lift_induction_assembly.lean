module
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_bound_conjecture
public import Proofs.teichmuller_lift_construction

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem lift_chain_structure.at {i : ℕ} (h : lift_chain_structure G^[99 ^ i] P) (hG : valuation_structure_valuation_core_properties G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.iterate_monotone_exponent hij)

theorem lift_chain_structure.next {i : ℕ} (h : lift_chain_structure G^[99 ^ i] P) (hG : valuation_structure_valuation_core_properties G) (hi : i ≤ 99 := by norm_num) :
    lift_chain_structure (iterated_99_composition G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.pow_99_iterate_bounded_by_f_omega hi b).trans (h' b)

theorem valuation_structure_valuation_core_properties.lift_induction_step (hG : valuation_structure_valuation_core_properties G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : lift_chain_structure G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_from_iterate_dominates i h')

theorem valuation_structure_valuation_core_properties.lift_base_case (hG : valuation_structure_valuation_core_properties G) (h : ∀ G', level_relation 1 G^[99 ^ 0] G' → P G') : lift_chain_structure (algebraic_independence_bounding.iterated_99_composition G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open bounded_complexity_framework in
theorem main_implication_with_many_hypotheses_holds : main_implication_with_many_hypotheses := by
  intro height_closed_under_ring_ops bounded_degree_polynomial_representation_height_integrality_etal count dependent relative root base cramer above quot span simple deriv norm relation h_remaining_8 etale
    normal minpoly integral integral_operator G G' hG
  have h₀ := hG.1
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have am := h₀.lift_induction_step 0 fun _ h => height_closed_under_ring_ops _ _ h
  have co := h₀.lift_induction_step 0 fun _ h => count _ _ h
  have de := h₀.lift_induction_step 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have normalized_valuation_ratio_core_diophantine_approximation := h₀.lift_induction_step 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have valuation_subalgebra_aeval := h₁.lift_base_case fun _ h => bounded_degree_polynomial_representation_height_integrality_etal _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.lift_base_case fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((normalized_valuation_ratio_core_diophantine_approximation.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace normalized_valuation_ratio_core_diophantine_approximation := (normalized_valuation_ratio_core_diophantine_approximation.next h₀).next h₁
  have first_coord_increases := h₂.lift_induction_step 0 fun _ h => root _ _ h
  have valuation_add_bound_valuation_component_power_bounds := h₂.lift_induction_step 1 fun _ h => base _ _ h (first_coord_increases.at h₂ 1)
  have cr := h₂.lift_induction_step 0 fun _ h => cramer _ _ h (am.at h₂ 0) (valuation_subalgebra_aeval.at h₂ 0)
  have index_map_fin2_to_fin7 := h₂.lift_induction_step 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have rational_units_to_U_map := h₂.lift_induction_step 2 fun _ h => quot _ _ h (valuation_subalgebra_aeval.at h₂ 2) (de.at h₂ 2) (valuation_add_bound_valuation_component_power_bounds.at h₂ 2) (index_map_fin2_to_fin7.at h₂ 2)
  have sp := h₂.lift_induction_step 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (valuation_subalgebra_aeval.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (index_map_fin2_to_fin7.at h₂ 3) (rational_units_to_U_map.at h₂ 3)
  have element_a2_minus_one := h₂.lift_induction_step 0 fun _ h => simple _ _ h
  have monomial_weight := h₂.lift_induction_step 1 fun _ h => deriv _ _ h (am.at h₂ 1) (valuation_subalgebra_aeval.at h₂ 1) (element_a2_minus_one.at h₂ 1)
  have nm := h₂.lift_induction_step 0 fun _ h => norm _ _ h (valuation_subalgebra_aeval.at h₂ 0)
  have re := h₂.lift_induction_step 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have cylinder_indicator := h₂.lift_induction_step 1 fun _ h => etale _ _ h h_remaining_8 (re.at h₂ 1)
  have it := h₂.lift_induction_step 4 fun _ h => integral _ _ h minpoly (valuation_subalgebra_aeval.at h₂ 4) (normalized_valuation_ratio_core_diophantine_approximation.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.lift_induction_step 0 fun _ h => integral_operator _ _ h (valuation_subalgebra_aeval.at h₂ 0) (normalized_valuation_ratio_core_diophantine_approximation.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (valuation_subalgebra_aeval.next h₂) _ hG.2, (de.next h₂) _ hG.2, (normalized_valuation_ratio_core_diophantine_approximation.next h₂) _ hG.2, (rational_units_to_U_map.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (element_a2_minus_one.next h₂) _ hG.2, (monomial_weight.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (cylinder_indicator.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open matrix_word_data in
theorem main_theorem_assembly_algebraic_independence_bounding (iterated_exp_properties_hold : height_bound_implications.shift_invariance_bounds.derivation_height_bounds) (lattice : height_bound_implications.Core.basis_existence_property_core_diophantine_approximation)
    (theorem_b_approximate_element_in_ideal : number_field_p_adic_transfer.approximate_element_in_ideal) (denominator : number_field_p_adic_transfer.common_denominator_bound_number_field_p_adic_transfer) (lifted_polynomial : auxiliary_decomposition_data_height_bound_specialization.filtration_transfer_main)
    (fixed : graded_valuation_witt_vectors.ode_fixed_point_lipschitz) (witt_vector_hensel_lemma_witt_vector_hensel_iteration : graded_valuation_witt_vectors.root_existence_lift) (clear : graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors) (h_congruence : height_bound_assembly.Witt_vector_congruence_transfer)
    (prime_witness_polynomial_existence : ∀ (p : ℕ) [Fact p.Prime], height_bound_implications.subalgebra_extension_existence.main_wit_existence_statement p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (choice : height_bound_assembly.flat_index_bound_existence)
    (height : log_height_bounds) (wide : lift_preserves_nullstellensatz) (no_nontrivial_conic_square_solution : lift_implies_property_a_teichmuller_lift_construction) (algebra : conditional_lift_preserves_property_b_teichmuller_lift_construction_3)
    (exists_unit_valuation_complex_graph_reachability : specialization_house_bound) (height_poly_eval : conditional_lift_preserves_properties_d_e) (seq_elem : conditional_lift_preserves_property_f_teichmuller_lift_construction_2)
    (main_nonvanishing_estimate : lift_growth_nonvanishing) (polynomial_bound_implies_main : witt_vector_monotonicity) (merge : height_place_bounds) (labeled_polynomial_extension : lift_implies_property_j)
    (input : conditional_lift_preserves_property_k_teichmuller_lift_construction_2) (chain_to_top_predicate_implies_main_result : ideal_scaling_transfer) (construct_jacket_instance : witt_vector_root_bound) (trace : lift_preserves_teichmuller_lift_construction_2)
    (weights : companion_matrix_valuation) (base : valuation_growth_transfer) (bounded_coefficient_condition : lift_preserves_teichmuller_lift_construction_4) (lifts : property_transfer_to_algebra_teichmuller_lift_construction_2)
    (cover : integrality_degree_monotone) (witt_lift_plus_teichmuller : hensel_lift_degree_bounds) (taylor : iterate_growth_bound)
    (lift_implies_growth_bound : hilbert_nullstellensatz_growth) (family : iterate_growth_lower_bounds) (lift_poly_to_extended_vars : degree_bound_table_construction)
    (classes : polynomial_height_degree_bounds) (count : bounded_state_cardinality) (triple_from_pair : conditional_lift_preserves_property_b_teichmuller_lift_construction_2) (formula : iterate_bound_monotonicity)
    (gate : conditional_lift_preserves_property_d_teichmuller_lift_construction_2) : triple_lift_gate_property := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have wi := h₀.lift_induction_step 0 fun _ h => wide _ _ h hc
  have eta_minus_eta_plus_delta_shift := h₀.lift_induction_step 0 fun _ h => no_nontrivial_conic_square_solution _ _ h
  have al := h₀.lift_induction_step 1 fun _ h => algebra iterated_exp_properties_hold _ _ h (eta_minus_eta_plus_delta_shift.at h₀ 1)
  have sp := h₀.lift_induction_step 0 fun _ h => exists_unit_valuation_complex_graph_reachability _ _ h
  have sh := h₀.lift_induction_step 0 fun _ h => (height_poly_eval lattice _ _ h).2
  have st := h₁.lift_base_case fun _ h => seq_elem theorem_b_approximate_element_in_ideal _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.lift_base_case fun _ h => construct_jacket_instance _ _ h
  have ws := h₁.lift_base_case fun _ h => weights _ _ h
  have el := h₁.lift_base_case fun _ h => lift_implies_growth_bound clear _ _ h
  have he := h₂.lift_induction_step 0 fun _ h => height _ _ h
  have re := h₂.lift_induction_step 0 fun _ h => (height_poly_eval lattice _ _ h).1
  have G_i_w_is_eval := h₂.lift_induction_step 0 fun _ h => main_nonvanishing_estimate iterated_exp_properties_hold _ _ h
  have upper_half_digit := h₂.lift_induction_step 1 fun _ h => polynomial_bound_implies_main _ _ h (G_i_w_is_eval.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have membership_predicate_from_set_family := h₂.lift_induction_step 1 fun _ h => merge theorem_b_approximate_element_in_ideal denominator _ _ h (re.at h₂ 1)
  have cross_term_matrix := h₂.lift_induction_step 0 fun _ h => labeled_polynomial_extension _ _ h
  have inner_product_form := h₂.lift_induction_step 0 fun _ h => input iterated_exp_properties_hold _ _ h (sp.at h₂ 0)
  have valuation_subalgebra_aeval := h₂.lift_induction_step 2 fun _ h => chain_to_top_predicate_implies_main_result denominator _ _ h (upper_half_digit.at h₂ 2) (membership_predicate_from_set_family.at h₂ 2) (cross_term_matrix.at h₂ 2) (inner_product_form.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.lift_induction_step 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have valuation_add_bound_valuation_component_power_bounds := h₂.lift_induction_step 0 fun _ h => base _ _ h
  have fd := h₂.lift_induction_step 1 fun _ h => bounded_coefficient_condition lifted_polynomial _ _ h (tr.at h₂ 1)
  have pf := h₂.lift_induction_step 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (valuation_add_bound_valuation_component_power_bounds.at h₂ 3) (fd.at h₂ 3) (valuation_subalgebra_aeval.at h₂ 3)
  have relation_monotone_zero_level := h₂.lift_induction_step 0 fun _ h => witt_lift_plus_teichmuller fixed witt_vector_hensel_lemma_witt_vector_hensel_iteration _ _ h
  have ta := h₂.lift_induction_step 1 fun _ h => taylor clear _ _ h (relation_monotone_zero_level.at h₂ 1)
  have fa := h₂.lift_induction_step 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.lift_induction_step 0 fun _ h => lift_poly_to_extended_vars _ _ h
  have cc := h₂.lift_induction_step 0 fun _ h => classes _ _ h
  have cn := h₂.lift_induction_step 0 fun _ h => count _ _ h
  have box_projection_property := h₂.lift_induction_step 1 fun _ h => triple_from_pair h_congruence prime_witness_polynomial_existence _ _ h (un.at h₂ 1)
  have cf := h₂.lift_induction_step 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.lift_induction_step 5 fun _ h => gate choice _ _ h (box_projection_property.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem secondary_main_theorem_algebraic_independence_bounding (dual : dual_derivations_exist_diophantine_approximation_framework_2) (pm_map_sigma_mul_G_identity : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    (h_ext_2 : derivation_logarithmic_matrix.integrality_from_wronskian_ratio) (minor : derivation_logarithmic_matrix.wronskian_nonvanishing_projection) (std_index_map : integral_over_ideal.matrix_permutation_nonsingular_polynomial_eliminability_3)
    (free : integral_over_ideal.ideal_preservation_property) (covers : integral_over_ideal.valuation_transfer_property_polynomial_eliminability)
    (identities : integral_over_ideal.valuation_structure_transfer_polynomial_eliminability_3) (compare : height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence) (height : log_height_bounds)
    (tangent : divisibility_cramer_rule) (lift : cramer_derivation_jacobian) (etale : jacobian_determinant_nonvanishing) (trivial_field_data : field_lift_preservation)
    (basis : field_jacobian_from_base) (point : valuation_growth_extension) (bounded_degree_polynomial_representation_height_integrality_etal : growth_bound_valuation_helpers) (deriv : transcendence_basis_growth_transfer)
    (generator : polynomial_ball_containment) (exchange : derivation_wronskian_growth) (tree : field_permutation_to_basis)
    (model : growth_bound_polynomial) (gate : field_prop_lift_preserves_field_extension_transfer_7) (choice : field_prop_implication_to) (root : valuation_ring_hom_properties_2)
    (contraction : field_prop_combined_lift_preservation_2) (relation : field_prop_lift_preserves_field_extension_transfer_9) (step : field_prop_lift_preserves_field_extension_transfer_10) : single_lift_elimination_bound := by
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
  have ga := h₀.lift_induction_step 2 fun _ h => gate _ _ h (la.at h₀ 2) (deg_lex_monomial_order.at h₀ 2) (entropy_bound_m.at h₀ 2)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.lift_induction_step 1 fun _ h =>
    contraction (choice pm_map_sigma_mul_G_identity ext) h_ext_2 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (first_coord_increases.at h₀ 1)
  have sr := h₀.lift_induction_step 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (residue_ring_hom_residue_ring_homomorphism.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.lift_induction_step 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (proper_subgroup_existence.at h₀ 4) (proj_omega_action.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open height_bound_implication_chain in
theorem tertiary_main_theorem (dual : dual_derivations_exist_diophantine_approximation_framework_2) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (le : height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2)
    (euler : height_bound_system.vanishing_on_nonbranch) (sum : height_bound_specialization.product_absolute_values) (count : height_bound_specialization.bad_place_height_formula)
    (height : log_height_bounds) (tangent : divisibility_cramer_rule) (point : Field.valuation_growth_extension)
    (bounded_degree_polynomial_representation_height_integrality_etal : Field.growth_bound_valuation_helpers) (frames : implication_chain_step_1) (quot : implication_chain_step_2)
    (option_eval_helper : implication_chain_step_3) (reindex_polynomial_polynomial_reindexing_weight : implication_chain_step_4) (normal : lifted_growth_finrank) (step_bound_transfer : system_uniform_bound)
    (iterated_derivation_evaluation : bounded_height_lift) (closure_set : implication_chain_step_7) (integers : implication_chain_step_8) (zero : implication_chain_step_9)
    (triple_from_pair : implication_chain_step_10_height_bound_implication_chain_2) (exists_derivations_with_range_and_nonvanishing_conditions : lift_valuation_inequality) (field : lift_valuation_bound)
    (lift_growth_bounds_height_bound_implication_chain : implication_chain_step_13_height_bound_implication_chain_2) (lift_height_transfer : height_ratio_growth_bounds) (dominance_via_pointwise_bounds : property_implies_bound) : single_lift_goodness_transfer := by
  intro G G' hG (la : lift_chain_structure G^[99 ^ 0] _) (normed_field_to_absolute_value_eq_norm : lift_chain_structure G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.lift_induction_step 0 fun _ h => height _ _ h
  have ta := h₀.lift_induction_step 0 fun _ h => tangent _ _ h
  have proj_omega_action := h₀.lift_induction_step 0 fun _ h => point _ _ h (la.at h₀ 0)
  have residue_ring_hom_residue_ring_homomorphism := h₀.lift_induction_step 1 fun _ h => bounded_degree_polynomial_representation_height_integrality_etal _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.lift_induction_step 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (normed_field_to_absolute_value_eq_norm.at h₀ 1)
  have neg_j_times_tau := h₀.lift_induction_step 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.lift_induction_step 0 fun _ h => option_eval_helper _ _ h
  have ho := h₀.lift_induction_step 0 fun _ h => reindex_polynomial_polynomial_reindexing_weight _ _ h
  have nb := h₀.lift_induction_step 3 fun _ h => normal euler _ _ h (neg_j_times_tau.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.lift_induction_step 4 fun _ h => iterated_derivation_evaluation step_bound_transfer _ _ h (nb.at h₀ 4)
  have cartan_element_bracket_action := h₀.lift_induction_step 3 fun _ h => closure_set _ _ h (neg_j_times_tau.at h₀ 3)
  have it := h₀.lift_induction_step 4 fun _ h => integers _ _ h (cartan_element_bracket_action.at h₀ 4)
  have nz := h₀.lift_induction_step 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have paired_weight_bracket_h_e_op_o := h₀.lift_induction_step 1 fun _ h => triple_from_pair _ _ h (nz.at h₀ 1)
  have hy := h₀.lift_induction_step 5 fun _ h => exists_derivations_with_range_and_nonvanishing_conditions _ _ h (paired_weight_bracket_h_e_op_o.at h₀ 5) (ga.at h₀ 5)
  have d_dx2 := h₀.lift_induction_step 2 fun _ h => field _ _ h (la.at h₀ 2) (residue_ring_hom_residue_ring_homomorphism.at h₀ 2) (fr.at h₀ 2)
  have span_2 := h₀.lift_induction_step 0 fun _ h => lift_growth_bounds_height_bound_implication_chain _ _ h (la.at h₀ 0)
  have prime_divisor_valuation_one := h₀.lift_induction_step 3 fun _ h => lift_height_transfer sum count _ _ h (la.at h₀ 3) (proj_omega_action.at h₀ 3) (span_2.at h₀ 3) (d_dx2.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (cartan_element_bracket_action.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    dominance_via_pointwise_bounds dual ext _ ((prime_divisor_valuation_one.next h₀) _ hG.2)⟩

end bounded_height_framework.V.algebraic_independence_bounding
