import Proofs.witt_vector_monomial_eval
import Proofs.witt_vector_jacobian
import Proofs.power_two_bound_existence
import Proofs.homogeneous_vanishing_bounds

namespace bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.matrix_word_data

def main_conjecture_implication : Prop := adelic_transcendence_setup.multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (power_of_two_bounds_2.base_5ary_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds) → oracle_property combined_degree_bound_bounded_height_framework →
  skew_product_data base_bound_hypothesis
def hypotheses_bundle_implies_property : Prop := graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors → weighted_degree_support.NullstellensatzCertificate → ∀ a G G', matrix_reduction_relation a G G' → derivative_decomposition_number_field_approximation_and_witt_vectors a G'

def step_three (a i : ℕ) : ℕ → ℕ := (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_eq_top_beyond_bound (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {G : ℕ → ℕ} (h : ∀ b, step_three a (i + 1) b ≤ G b) : matrix_reduction_relation a (step_three a i) G :=
  ((f_is_additive a).2.2 _ (f_is_additive a).1).2.2.2 i G h

theorem relation_between_iterates_number_field_approximation_and_witt_vectors (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (h : i < j := by norm_num) : matrix_reduction_relation a (step_three a i) (step_three a j) :=
  step_eq_top_beyond_bound f_is_additive fun b => ((f_is_additive a).2.2 _ (f_is_additive a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure cover_data_structure : Prop where
  f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors
  function_growth_bounds : iterate_bound_on_shifted_value
  recursive_finset : hypothesis_bundle_number_field_approximation_and_witt_vectors
  bound_with_fin_indices : main_conjecture_implication
  wide : step_base_to_main
  seq_elem : step_algebra_to_rational
  polynomial_bound_implies_main : step_rational_variant
  bounded_degree_polynomial_representation_height_integrality_etal : step_input_to_final
  root : step_teichmuller_lift
  trace : graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_3
  bounded_coefficient_condition : graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_3
  cover : graph_property_chain_with_triviality
  lift_implies_growth_bound : hypotheses_bundle_implies_property
  variable_inclusion_map_substitution_polynomial_construction : exact_seq_implies_lift
  vanishing : witt_vector_vanishing_transfer_number_field_approximation_and_witt_vectors_2
  components : minimal_prime_specialization
  one : implication_from_number_field_approximation_and_witt_vectors_3
  norm : unit_ball_coefficient_bounds
  taylor : implication_from_number_field_approximation_and_witt_vectors_5
  family : implication_from_multiple_properties
  skew_product_data_2 : skew_product_data witt_vector_rational_function_construction
  formula : prop_implication_to_height_bound

theorem main_covering_result (s : cover_data_structure)
    (bound_with_fin_indices : adelic_transcendence_setup.multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (power_of_two_bounds_2.base_5ary_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds)) (pass : oracle_property combined_degree_bound_bounded_height_framework)
    (clear : graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors) (elim : weighted_degree_support.NullstellensatzCertificate) (lifts : transfer_of_height_bound) (sizes : height_bound_assembly.height_bound_by_places_height_bound_assembly_2) (a : ℕ) :
    lift_chain_structure (step_three a 7) (prop_height_bound_statement a) := by
  have up : ∀ i j, i < j → matrix_reduction_relation a (step_three a i) (step_three a j) := fun _ _ h => relation_between_iterates_number_field_approximation_and_witt_vectors s.f_is_additive h
  have leaf : ∀ {P}, skew_product_data P → ∀ j, P (step_three a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have grow_function : ∀ b Q, step_three a 2 (b + Q) ≤ (Q + 2) ^ step_three a 2 b := fun b Q => by
    have := s.function_growth_bounds a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.bound_with_fin_indices bound_with_fin_indices pass) 0)
  have st := s.seq_elem a _ _ (up 2 3 (by norm_num)) grow_function wi (leaf s.recursive_finset.algebra 1) (leaf s.recursive_finset.short 1)
    (leaf s.recursive_finset.witt_vector_algebra_map 1)
  have upper_half_digit := s.polynomial_bound_implies_main a _ _ (up 3 4 (by norm_num)) (leaf s.recursive_finset.main_nonvanishing_estimate 2) (leaf s.recursive_finset.witt_vector_algebra_map 2) st
  have addition_is_invariant := s.bounded_degree_polynomial_representation_height_integrality_etal a _ _ (up 4 5 (by norm_num)) upper_half_digit (leaf s.recursive_finset.merge 3) (leaf s.recursive_finset.rho_def 3)
    (leaf s.recursive_finset.input 3) (leaf s.recursive_finset.witt_vector_algebra_map 3) (leaf s.recursive_finset.height 3)
  have hermitian_ratio := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.bounded_coefficient_condition a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) hermitian_ratio)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.recursive_finset.weights 4) (leaf s.recursive_finset.base 4) de addition_is_invariant
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.variable_inclusion_map_substitution_polynomial_construction a _ _ (up 1 3 (by norm_num)) hermitian_ratio)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.variable_inclusion_map_substitution_polynomial_construction a _ _ (up 1 2 (by norm_num)) hermitian_ratio))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.recursive_finset.witt_lift_plus_teichmuller 0))
    (s.lift_implies_growth_bound clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (step_eq_top_beyond_bound s.f_is_additive h) fa (leaf s.skew_product_data_2 5) pr

theorem conjunction_of_two_properties (initial : wit_shift_jacobian_transfer) (linear : wit_jacobian_composition) (pair_generator : block_matrix_determinant_condition_matrix_quadratic_forms)
    (witt_lift_plus_teichmuller : implication_to_number_field_approximation_and_witt_vectors_2) (weight_ideal : implication_to_number_field_approximation_and_witt_vectors_3) (galois_point_extension : implication_to_shifted_determinant_invariance) (order : implication_to_support_weight_bound)
    (fin2_decompose : implication_to_evaluation_identity) (tensor : implication_to_main_elimination_number_field_approximation_and_witt_vectors_3) : weight_predicate_ideal ∧ teichmuller_lift_norm_bounds :=
  ⟨weight_ideal (witt_lift_plus_teichmuller linear),
    tensor (galois_point_extension linear initial) (order linear initial (witt_lift_plus_teichmuller linear)) pair_generator (fin2_decompose linear initial)⟩

end bounded_height_framework_2.V.four_distinct_indices
