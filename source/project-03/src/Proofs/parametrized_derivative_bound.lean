import Proofs.iterated_map_growth
import Proofs.growth_bound_schwarz_lemma
import Proofs.polynomial_coeff_height_bounds
import Proofs.power_bound_inequalities
import Proofs.good_sequence_degree_bound
import Proofs.witt_vector_lifting_bound
import Proofs.witt_poly_iterate_bound
import Proofs.tower_growth_inequalities
import Proofs.tower_growth_iteration
import Proofs.bounded_degree_height_bounds
import Proofs.witt_vector_descent
import Proofs.witt_vector_evaluation_4
import Proofs.witt_vector_growth_bound
import Proofs.witt_monotonicity_bounds
import Proofs.number_field_approximation_4
import Proofs.degree_monotone_power_bounds
import Proofs.growth_bounds_approximation
import Proofs.teichmuller_lift_bound
import Proofs.number_field_approximation_3
import Proofs.specialize_monomial_house_bound
import Proofs.nat_pow_arithmetic_bounds
import Proofs.polynomial_coefficient_norm_3
import Proofs.witt_vector_predicate
import Proofs.polynomial_height_properties
import Proofs.height_exponential_lower_bounds
import Proofs.abc_inequality_log
import Proofs.oracle_degree_bound_2
import Proofs.property_transfer_algebra

namespace bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data

theorem hypothesis_bundle_main_result : hypothesis_bundle_number_field_approximation_and_witt_vectors :=
  ⟨hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_instance_number_field_approximation_and_witt_vectors_2, hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_32, hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_27,
    hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_implies_matrix_nonsingular, hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_for_schwarz_lemma_estimate, hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_transfer_auxiliary_polynomial_vanishing,
    hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_relation_number_field_approximation_and_witt_vectors, hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_instance_number_field_approximation_and_witt_vectors_3, hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_number_field_approximation_and_witt_vectors_2,
    hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_instance_number_field_approximation_and_witt_vectors_2, hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_implies_perturbation_approximation, hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_evaluation_consequence⟩

theorem parametrized_bound_at_level_six (a : ℕ) : inductive_decomposition_scheme a (step_three a 6) fun _ => True := by
  have up : ∀ i j, i < j → matrix_reduction_relation a (step_three a i) (step_three a j) := fun _ _ h => relation_between_iterates_number_field_approximation_and_witt_vectors growth_hierarchy_axioms_instance h
  have leaf : ∀ {P}, induction_scheme_wrapper_number_field_approximation_and_witt_vectors P → ∀ j, P (step_three a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have sum_elim_reindex : ∀ b Q, step_three a 2 (b + Q) ≤ (Q + 2) ^ step_three a 2 b := fun b Q => by
    have := iterate_bound_on_shifted_value_main a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := hypothesis_bundle_main_result
  have wi := main_result_implication_base_to_prime a _ _ (up 1 2 (by norm_num))
    (leaf (main_result_43 power_of_two_bounds_2.multisorted_complexity_relation oracle_property_combined_degree_bound_relation) 0)
  have st := main_result_6 a _ _ (up 2 3 (by norm_num)) sum_elim_reindex wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.formally_smooth_local_ring_case 1)
  have upper_half_digit := main_result_instance_number_field_approximation_and_witt_vectors_4 a _ _ (up 3 4 (by norm_num)) (leaf s.main_nonvanishing_estimate 2) (leaf s.formally_smooth_local_ring_case 2) st
  have valuation_subalgebra_aeval := main_result_placeholder_number_field_approximation_and_witt_vectors a _ _ (up 4 5 (by norm_num)) upper_half_digit (leaf s.merge 3) (leaf s.build_covering_data 3)
    (leaf s.input 3) (leaf s.formally_smooth_local_ring_case 3) (leaf s.height 3)
  have first_coord_increases := main_result_step_teichmuller_lift a _ _ (up 0 1 (by norm_num))
  have de := graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_2 a _ _ (up 2 5 (by norm_num))
    (graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_2 a _ _ (up 1 2 (by norm_num)) first_coord_increases)
  exact main_result_parametrized_bound property_transfer_to_algebra_teichmuller_lift_construction_3 a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de valuation_subalgebra_aeval

theorem derivative_decomposition_at_level_three (clear : graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors) (elim : weighted_degree_support.resultant_weight_bound) (a : ℕ) :
    derivative_decomposition_number_field_approximation_and_witt_vectors a (step_three a 3) :=
  main_hypotheses_bundle_inhabited clear elim a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) growth_hierarchy_axioms_instance)

end bounded_height_framework.V.four_distinct_indices
