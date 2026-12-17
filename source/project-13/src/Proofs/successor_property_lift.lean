import Proofs.iterated_map_growth
import Proofs.polynomial_system_jacobian
import Proofs.schanuel_proposition
import Proofs.scaled_weight_function
import Proofs.sieve_tower_construction

namespace bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding

structure main_result_hypotheses_bundle : Prop where
  f_is_additive : good_function_property_number_field_approximation_and_witt_vectors
  height : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_growth_bound_algebraic_independence_bounding
  root : induction_scheme_wrapper_number_field_approximation_and_witt_vectors parametrized_height_bounds.log_height_bounds_2
  kernel : induction_scheme_wrapper_number_field_approximation_and_witt_vectors growth_function_dominance
  inverse : induction_scheme_wrapper_number_field_approximation_and_witt_vectors resultant_height_bounds_3
  parameters : base_case_implication_number_field_approximation_and_witt_vectors
  factor : weighted_sum_change_implies_height_bound_factor
  generator : intermediate_field_evaluation
  model : full_hypothesis_chain_implies_specialized_valuation_dichotomy

variable (s : main_result_hypotheses_bundle) (a : ℕ)
include s

theorem successor_preserves_property {P : (ℕ → ℕ) → Prop} (h : induction_scheme_wrapper_number_field_approximation_and_witt_vectors P) (j : ℕ) : P (step_three a (j + 1)) :=
  h a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors s.f_is_additive j.succ_pos)

theorem double_successor_property (j : ℕ) : hilbert_17_extension_property a (step_three a (j + 2)) :=
  s.parameters a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) s.f_is_additive (by omega)) (successor_preserves_property s a s.kernel 0)

theorem property_a_holds : growth_function_lower_bounds a (step_three a 3) :=
  s.generator a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) s.f_is_additive) (successor_preserves_property s a s.height 1)
      (double_successor_property s a 0)
    (s.factor a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) s.f_is_additive) (successor_preserves_property s a s.root 0)
        (successor_preserves_property s a s.height 0))

theorem namespace_auxiliary_vanishing_and_main_results (lift : height_bound_framework_2.recursive_height_bound_chain.existence_of_specialized_valuation_extension)
    (free : integral_over_ideal.specialization_preserves_relation)
    (covers : integral_over_ideal.specialization_transfer_property_polynomial_eliminability) : lift_chain_structure (step_three a 4) (specialized_valuation_extension_or_structured_system a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_beyond_bound s.f_is_additive h) (successor_preserves_property s a s.height 2)
      (double_successor_property s a 1)
    (property_a_holds s a) (successor_preserves_property s a s.inverse 2)

end bounded_height_framework.V.four_distinct_indices
