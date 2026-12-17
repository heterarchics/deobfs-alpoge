import Proofs.transcendence_degree_bounds_2

namespace bounded_height_framework.transcendence_degree_height_bounds
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness

structure cone_hypotheses : Prop where
  sizes : height_bound_valuation_framework.approximation_condition_weighted_triple_approximation
  mv_poly_coeff_bounds : height_bound_valuation_framework.valuation_polynomial_factorization_lift_preservation_main_theorems
  fraction : height_bound_valuation_framework.integral_criterion_valuation
  index_indicator : height_bound_valuation_framework.l_function_analytic
  descend : height_bound_valuation_framework.ramification_height
  rational_scaling : height_bound_valuation_framework.rational_scaling_and_valuation
  quotient_formally_unramified_five_adic_dvr_construction : height_bound_valuation_framework.derivation_integral_closure
  poly_derivations : height_bound_valuation_framework.option_polynomial_derivations
  wronskian_indep : height_bound_valuation_framework.jacobian_factorization_lift_preservation_main_theorems
  integral_closure : derivation_valuation_main.integral_closure_under_division fun _ _ _ _ => True
  valuation_subring_4 : geometric_height_bound_statements.valuation_subring_existence_statement
  base : geometric_height_bound_statements.number_field_valuation_subring_maps
  closure : main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem
  count : chart_data_matrix_quadratic_forms.bad_place_height_formula
  trdeg : property_v_rational_descent
  basis : property_v_derivations_basis_kahler_differential_scheme_theory_2
  evaluation : property_v_evaluation_determinant
  basic : has_nat_size.coefficient_norm_option_reindexing
  monic : has_nat_size.algebraic_element_minimal_polynomial_bounded_complexity_framework
  charpoly : has_nat_size.charpoly_degree_bound_bounded_complexity_framework
  companion_matrix_bounds : has_nat_size.algebraic_sum_product_matrix
  l1_norm_submultiplicative : has_nat_size.algebraic_division_closure
  tower_growth_function_number_field_approximation_and_witt_vectors : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors
  root : parametrized_height_bounds.log_height_bounds_2 (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9]
  height : height_bound_from_witness (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9]
  sized : germ_transcendence_height
  reg : germ_closure_properties_height_bound_roth_theorem_2
  regular : germ_adjoin_propagation
  transfer : height_bound_roth_theorem.ghost_map_span_estimate

structure valuation_subring_axioms : Prop where
  main_result_height_bound_roth_theorem_6 : transcendence_degree_height_bounds.finite_solution_bound
  poly_coeff_norm : transcendence_degree_height_bounds.derivation_nonvanishing_bound
  degree_transfer_for_shifted_sequence_alias : transcendence_degree_height_bounds.bounded_dependence_growth
  inductive_step_for_main_existence_number_field_approximation_and_witt_vectors_2 : transcendence_degree_height_bounds.intermediate_field_evaluation
  valuation_subring_closure_3 : transcendence_degree_height_bounds.main_lift_implication
  prop_implication_chain_d_result : transcendence_degree_height_bounds.final_lift_implication
  resultant_integrality_valuation_2 : transcendence_degree_height_bounds.prop_chain_with_one_hypothesis
  galois_invariant_implies_alg_closed_kahler_derivation_valuation_main : transcendence_degree_height_bounds.opaque_prop_2
  lift_preserves_transcendental_extension_main : transcendence_degree_height_bounds.prop_implies_of_relation
  independence_transfer_2 : transcendence_degree_height_bounds.prop_with_bound_and_opaque_hypotheses
  wronskian_monomial_properties_2 : transcendence_degree_height_bounds.wronskian_monomial_properties
  degree_monotonicity : transcendence_degree_height_bounds.trivial_unit_group_transfer
  norm_valuation_power : transcendence_degree_height_bounds.norm_valuation_power_rules
  lift_preserves : transcendence_degree_height_bounds.implication_from_and
  valuation_aeval_scaling : transcendence_degree_height_bounds.conditional_transfer_to_prime
  pair_height_bounds_2 : transcendence_degree_height_bounds.pair_height_bounds
  iterate_bound_nonvanishing_2 : transcendence_degree_height_bounds.iterate_bound_nonvanishing
  axioms_step_to_global_bound : transcendence_degree_height_bounds.base_implies_global_bound
  lift_preserves_implications_height_bound_counting_lift_2 : transcendence_degree_height_bounds.error_bound_with_log_factor
  lift_preserves_counting_bounds_height_bound_counting_lift_2 : transcendence_degree_height_bounds.lift_preserves_counting_bounds_height_bound_counting_lift_3
  mv_poly_selector_height : transcendence_degree_height_bounds.shifted_error_bound
  main_chain : transcendence_degree_height_bounds.main_theorem_chain_transcendence_degree_height_bounds
  h_size_growth : transcendence_degree_height_bounds.size_growth_decomposition_conditions
  main_chain_3 : transcendence_degree_height_bounds.main_theorem_chain_3_transcendence_degree_height_bounds
  size_growth : transcendence_degree_height_bounds.size_growth_bounds
  size_bound_implies_iterated_bound_main : transcendence_degree_height_bounds.size_depth_complexity_upper_bounds
  spec_ring_hom : transcendence_degree_height_bounds.specialization_ring_hom_algebraic_independence
  depth_size_tower : transcendence_degree_height_bounds.depth_size_tower_bounds
  conjecture_main_statement_holds : transcendence_degree_height_bounds.complexity_error_bound_estimates
  abstract_implies_sharp_mordell_all : transcendence_degree_height_bounds.parametric_bound_transfer

theorem iterate_divisibility {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → admissible_growth a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    matrix_reduction_step a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.sum_elim_reindex x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem main_conclusion_from_bundle_transcendence_degree_height_bounds (k : cone_hypotheses) (p : valuation_subring_axioms) : iterated_transcendence_bound :=
  p.main_chain_3 k.tower_growth_function_number_field_approximation_and_witt_vectors (p.main_chain k.basic k.monic k.charpoly k.companion_matrix_bounds k.l1_norm_submultiplicative) (p.h_size_growth k.sized) k.root
    k.height

theorem pair_valuation_transfer_at_iterate (k : cone_hypotheses) (p : valuation_subring_axioms) (a : ℕ) : pair_valuation_transfer a (function_growth_bounds a)^[99 ^ 2 * (2 * a + 1)] := by
  have chain_from_atTop_convergence := main_conclusion_from_bundle_transcendence_degree_height_bounds k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → matrix_reduction_step a (function_growth_bounds a)^[i] (function_growth_bounds a)^[j] := fun _ _ => iterate_divisibility chain_from_atTop_convergence
  have tm := p.independence_transfer_2 _ _ (function_growth_bounds a)^[99 * c] (chain_from_atTop_convergence 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.galois_invariant_implies_alg_closed_kahler_derivation_valuation_main k.integral_closure p.main_result_height_bound_roth_theorem_6 _ _ _ (st 1 99 one_pos le_rfl))
    (p.lift_preserves_transcendental_extension_main p.main_result_height_bound_roth_theorem_6 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.wronskian_monomial_properties_2 k.closure k.wronskian_indep k.valuation_subring_4 p.poly_coeff_norm _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem core_existence_from_depth (k : cone_hypotheses) (p : valuation_subring_axioms) (g : ℕ) : Core g (size (depth g)) := by
  have chain_from_atTop_convergence := main_conclusion_from_bundle_transcendence_degree_height_bounds k p (g + 1)
  have bound := p.size_growth g
  have restrict_to_left_component := pair_valuation_transfer_at_iterate k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound restrict_to_left_component
  have st : ∀ i j, 0 < i → 99 * i ≤ j → matrix_reduction_step (g + 1) (function_growth_bounds (g + 1))^[i] (function_growth_bounds (g + 1))^[j] :=
    fun _ _ => iterate_divisibility chain_from_atTop_convergence
  have re := fun j hj => p.degree_transfer_for_shifted_sequence_alias _ _ _ (st 1 j one_pos hj)
  have ge := p.inductive_step_for_main_existence_number_field_approximation_and_witt_vectors_2 _ _ _ (st 1 99 one_pos le_rfl)
  have property_B_monotone_in_R := p.valuation_subring_closure_3 k.mv_poly_coeff_bounds k.fraction k.index_indicator k.descend k.rational_scaling k.quotient_formally_unramified_five_adic_dvr_construction
    k.poly_derivations _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have eval_sum_poly := p.prop_implication_chain_d_result k.mv_poly_coeff_bounds k.wronskian_indep _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) property_B_monotone_in_R
  have unit_valuation_one_implies_isometry := p.resultant_integrality_valuation_2 k.wronskian_indep _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) eval_sum_poly
  have la := fun j hj => p.norm_valuation_power k.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ _ (st (99 ^ 2 * c) j (by omega) hj) restrict_to_left_component
  have substitution_hom := fun j hj => p.pair_height_bounds_2 k.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ _ (st 1 j one_pos hj)
  have first_coord_increases := p.degree_monotonicity _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) unit_valuation_one_implies_isometry
  have valuation_subalgebra_aeval := p.lift_preserves k.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) first_coord_increases
  have fa := p.valuation_aeval_scaling k.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (substitution_hom _ (by omega))
    (la _ (by omega)) valuation_subalgebra_aeval
  have hg := p.iterate_bound_nonvanishing_2 k.nonempty_extension_existence_valuation_ideal_multiplicative_properties k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (substitution_hom _ (by omega)) fa
  exact ⟨_, chain_from_atTop_convergence _ (by omega), substitution_hom _ (by omega), hg, p.axioms_step_to_global_bound _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem height_bound_triple_conclusion (k : cone_hypotheses) (p : valuation_subring_axioms)
    (h : germ_height_bound_main (fun n β d => error_schedule_ab (n + d) β) fun n β d L => L + error_schedule_ab (n + d) β) :
    error_bound_conclusion_a_transcendence_degree_height_bounds_3 ∧ error_bound_conclusion_b_transcendence_degree_height_bounds_3 ∧ error_bound_with_additive_error_transcendence_degree_height_bounds_3 := by
  have good := p.depth_size_tower k.reg k.regular k.transfer p.main_result_height_bound_roth_theorem_6 p.spec_ring_hom _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.abstract_implies_sharp_mordell_all (p.size_bound_implies_iterated_bound_main k.tower_growth_function_number_field_approximation_and_witt_vectors)
  have lang := h₂ (p.lift_preserves_counting_bounds_height_bound_counting_lift_2 k.sizes _ _ _ _ (core_existence_from_depth k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.lift_preserves_implications_height_bound_counting_lift_2 k.sizes _ _ _ _ (core_existence_from_depth k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold error_bound_conclusion_b_transcendence_degree_height_bounds_3 height_bound_valuation_framework.counting_bound_ratio_form at lang
  have holds := p.mv_poly_selector_height k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at holds
  exact h₃ holds

theorem recursive_bound_triple_conclusion (k : cone_hypotheses) (p : valuation_subring_axioms) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (size_bound_transcendence_degree_height_bounds g) = triple_bound_transcendence_degree_height_bounds g)
    (h : germ_height_bound_main (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    error_bound_with_degree_bound_transcendence_degree_height_bounds_2 ∧ error_bound_variant ∧ error_bound_with_alternate_degree := by
  have good := p.depth_size_tower k.reg k.regular k.transfer p.main_result_height_bound_roth_theorem_6 p.spec_ring_hom _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ triple_bound_transcendence_degree_height_bounds g * (d * (1 + Real.log d) ^ triple_bound_transcendence_degree_height_bounds g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.conjecture_main_statement_holds (p.size_bound_implies_iterated_bound_main k.tower_growth_function_number_field_approximation_and_witt_vectors)
  have lang := h₂ (p.lift_preserves_counting_bounds_height_bound_counting_lift_2 k.sizes _ _ _ _ (core_existence_from_depth k p) nonneg good)
  refine ⟨h₁ (p.lift_preserves_implications_height_bound_counting_lift_2 k.sizes _ _ _ _ (core_existence_from_depth k p) nonneg good), lang, ?_⟩
  unfold error_bound_variant at lang
  have holds := p.mv_poly_selector_height k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at holds
  exact h₃ holds

end bounded_height_framework.transcendence_degree_height_bounds
