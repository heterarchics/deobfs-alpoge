import Proofs.hensel_lift_transcendence
import Proofs.matrix_reduction_data
import Proofs.weighted_sum_change_vars

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open bounded_height_framework bounded_height_framework.V witt_vector_height_assembly.step_finite_decomposition bounded_height_framework.V.algebraic_independence_bounding

structure one_structure : Prop where
  matrix_column_reordering_with_nonzero_leading_entries : matrix_column_reordering_existence
  std_index_map : column_elimination_coefficient_existence
  choice : implication_chain_1_hensel_lift_main_2
  sections : main_implication_chain_hensel_lift_transcendence
  model : degree_bound_transfer_hensel_lift_transcendence
  gate : witness_transfer

theorem point_formula_conclusion (s : one_structure) (span : valuation_filtration_witt_vectors.witt_filter_properties) (bounded : polynomial_l1_norm_height)
    (f_is_additive : fast_growing_hierarchy_witness)
    (aux : existence_of_Q_for_polynomial_system_witt_vector_approximation_2_2) (weight_ideal : weight_predicate_ideal) (tensor : teichmuller_lift_norm_bounds) {a : ℕ}
    (point : rational_function_separation_witt_vector_approximation_2 a (step_three a 6)) (formula : number_field_height_bound_witt_vector_approximation_2 a (step_three a 7)) :
        lift_chain_structure (step_three a 8) (main_height_bound_statement_witt_vector_approximation_2 a) :=
  fun _ h => s.gate f_is_additive (s.choice s.matrix_column_reordering_with_nonzero_leading_entries s.std_index_map)
      (s.sections span s.std_index_map aux weight_ideal tensor) a _ _
    (step_eq_top_beyond_bound f_is_additive h) (s.model bounded f_is_additive a _ _ (step_eq_top_beyond_bound f_is_additive fun _ => le_rfl) point) formula

structure two_structure : Prop where
  integer : height_scaling_lemma
  normalized_weyl_element : tower_exponential_bounds
  simple : taylor_trailing_degree
  evaluation_sum_endomorphism : hensel_lift_power_series_hensel_lift_transcendence
  relation : resultant_degree_bounds_4
  height : height_bounds_number_field
  mono : submatrix_preservation_hensel_lift_transcendence_2
  curve_decomposition_on_zero_set : power_series_coeff_one
  constraint_poly_hensel_lift_transcendence : extended_system_construction_hensel_lift_transcendence
  step : main_log_height_bound
  reduce_to_single_pivot : iterated_growth_contradiction
  bound : factorial_growth_bound_hensel_lift_main_2

theorem gate_and_symbols_conclusion (s : two_structure) (f_is_additive : fast_growing_hierarchy_witness) (gate : ∀ a, main_height_bound_statement_witt_vector_approximation_2 a (step_three a 8))
    (symbols : schanuel_height_assembly)
    (hD : number_field_height_closure.step_down_property number_field_height_closure.step_down_property.large_bound_expr) (morphism_evaluation_at_points : number_field_height_closure.height_bound_trivial_case
        number_field_height_closure.b_times_b_plus_six_plus_one) (hM : number_field_height_closure.monotonicity_in_parameters_number_field_height_closure) :
    (∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (tower_growth_bound_holds d n)) ∧ diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 :=
  have main := s.reduce_to_single_pivot hD morphism_evaluation_at_points hM (s.step s.simple
    (s.curve_decomposition_on_zero_set s.evaluation_sum_endomorphism s.relation) s.constraint_poly_hensel_lift_transcendence s.height s.mono symbols (s.normalized_weyl_element f_is_additive s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
