import Proofs.hensel_lift_interpolation
import Proofs.matrix_reduction_bundle
import Proofs.iterated_map_growth

namespace bounded_height_framework.One
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

structure one_structure : Prop where
  matrix_reduction_existence_hensel_lift_main_2_3 : matrix_reduction_existence_hensel_lift_main_2_2
  std_index_map : coefficient_expansion_of_next_lead_hensel_lift_main_2_2
  choice : implication_chain_1_hensel_lift_main_2
  sections : implication_chain_2_hensel_lift_main_2
  model : theorem_chain_two_field_jacobian_criterion_main
  gate : implication_chain_3_hensel_lift_main_2

theorem one_main_theorem (s : one_structure) (span : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (bounded : polynomial_l1_norm_height) (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors)
    (aux : wit_good_polynomial_existence) (weight_ideal : weight_predicate_ideal) (tensor : teichmuller_lift_norm_bounds) {a : ℕ}
    (point : symmetry_extension_statement a (step_three a 6)) (formula : witt_vector_height_bound_number_field_approximation_and_witt_vectors a (step_three a 7)) : lift_chain_structure (step_three a 8) (main_estimate_number_field_approximation_and_witt_vectors a) :=
  fun _ h => s.gate f_is_additive (s.choice s.matrix_reduction_existence_hensel_lift_main_2_3 s.std_index_map) (s.sections span s.std_index_map aux weight_ideal tensor) a _ _
    (step_eq_top_beyond_bound f_is_additive h) (s.model bounded f_is_additive a _ _ (step_eq_top_beyond_bound f_is_additive fun _ => le_rfl) point) formula

structure two_structure : Prop where
  integer : core_height_transfer_hensel_lift_main_2_2
  normalized_weyl_element : tower_exponential_bounds
  simple : taylor_trailing_degree
  power_series_ratio : hensel_lift_power_series_hensel_lift_main_2
  relation : resultant_degree_bounds_3
  height : height_bound_evaluation
  mono : submatrix_height_monotonicity_hensel_lift_main_2_2
  curve_decomposition_on_zero_set : power_series_coeff_one
  build_covering_data : auxiliary_system_construction
  step : main_log_height_bound
  reduce_to_single_pivot : iterated_growth_contradiction
  bound : factorial_growth_bound_hensel_lift_main_2

theorem two_main_theorem_hensel_lift_main_2 (s : two_structure) (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (gate : ∀ a, main_estimate_number_field_approximation_and_witt_vectors a (step_three a 8)) (symbols : schanuel_height_assembly)
    (hD : step_down_property dual_extension_main_theorem.large_bound_expr) (morphism_evaluation_at_points : height_bound_property_algebraic_height_bounds_5_2 b_times_b_plus_six_plus_one) (hM : monotonicity_property_algebraic_height_bounds_5) :
    (∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (main_property_holds_unconditionally d n)) ∧ diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 :=
  have main := s.reduce_to_single_pivot hD morphism_evaluation_at_points hM (s.step s.simple (s.curve_decomposition_on_zero_set s.power_series_ratio s.relation) s.build_covering_data s.height s.mono symbols
    (s.normalized_weyl_element f_is_additive s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end bounded_height_framework.One
