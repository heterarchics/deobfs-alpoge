import Proofs.weighted_sum_change_vars
import Proofs.auxiliary_data_height_bound
import Proofs.nullstellensatz_height_lift
import Proofs.auxiliary_height_bound
import Proofs.diophantine_height_bound
import Proofs.iterated_power_growth_bound

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

structure full_structural_bundle_witt_vector_approximation_2 : Prop where
  f_is_additive : fast_growing_hierarchy_witness
  height : induction_scheme_wrapper_number_field_approximation_and_witt_vectors bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2
  root : induction_scheme_wrapper_number_field_approximation_and_witt_vectors bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.log_height_bounds_2
  kernel : induction_scheme_wrapper_number_field_approximation_and_witt_vectors growth_function_dominance
  inverse : induction_scheme_wrapper_number_field_approximation_and_witt_vectors resultant_height_bounds_3
  parameters : base_case_implication_number_field_approximation_and_witt_vectors
  factor : divisor_height_prop_from_growth
  generator : intermediate_field_evaluation
  model : main_implication_statement_witt_vector_approximation_2

variable (s : full_structural_bundle_witt_vector_approximation_2) (a : ℕ)
include s

theorem successor_preserves_property {P : (ℕ → ℕ) → Prop} (h : induction_scheme_wrapper_number_field_approximation_and_witt_vectors P) (j : ℕ) : P (step_three a (j + 1)) :=
  h a _ _ (relation_monotone_in_index s.f_is_additive j.succ_pos)

theorem double_successor_property (j : ℕ) : polynomial_annihilator_existence a (step_three a (j + 2)) :=
  s.parameters a _ _ (relation_monotone_in_index (i := 1) s.f_is_additive (by omega)) (successor_preserves_property s a s.kernel 0)

theorem property_a_holds : growth_function_lower_bounds a (step_three a 3) :=
  s.generator a _ _ (relation_monotone_in_index (i := 2) s.f_is_additive) (successor_preserves_property s a s.height 1)
      (double_successor_property s a 0)
    (s.factor a _ _ (relation_monotone_in_index (i := 1) s.f_is_additive) (successor_preserves_property s a s.root 0)
        (successor_preserves_property s a s.height 0))

theorem lift_free_covers_implies_property_witt_vector_approximation_2 (lift : height_bound_framework_3.recursive_height_bound_chain.extension_property_height_reduction_system)
    (free : multivariate_polynomial_homogeneous.recursive_system_structure.algebraic_independence_preservation_integral_over_ideal)
    (covers : multivariate_polynomial_homogeneous.recursive_system_structure.valuation_transfer_property_integral_over_ideal) : lift_chain_structure (step_three a 4) (rational_function_separation_witt_vector_approximation_2 a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_beyond_bound s.f_is_additive h) (successor_preserves_property s a s.height 2)
      (double_successor_property s a 1)
    (property_a_holds s a) (successor_preserves_property s a s.inverse 2)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
