import Proofs.iterated_map_height_bounds
import Proofs.divisibility_closure
import Proofs.transcendence_degree_derivations
import Proofs.transcendence_degree_derivation
import Proofs.iterated_composition_bounds
import Proofs.algebraic_independence_iterate
import Proofs.valuation_rename_mul_bound
import Proofs.polynomial_size_bounds
import Proofs.homogeneous_aeval_scaling
import Proofs.transcendence_derivation
import Proofs.growth_iteration_bound
import Proofs.derivation_height_main
import Proofs.iterated_growth_bound_2
import Proofs.conditional_height_bound
import Proofs.growing_function_iteration_2
import Proofs.bounded_algebraic_dependence
import Proofs.degree_monotonicity_height
import Proofs.option_eval_commutes

namespace bounded_height_framework.recursive_bound_theorems.derivation_height_main

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main

theorem iterate_pair_distinct (i j : ℕ) (h : i < j := by norm_num) :
    level_relation 1 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance) (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  separated_iterates h

theorem base_and_iterate_distinct (j : ℕ) (h : 0 < j := by norm_num) : level_relation 1 defined_nat_function_instance (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) := by
  have := iterate_pair_distinct 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem iterate_satisfies_property (i : ℕ) (h : 0 < i := by norm_num) : derivation_height_bounds (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance) :=
  eventually_dominated_iterated_composition _ fun b => by
    have := (base_and_iterate_distinct i h).2 b
    rwa [Function.iterate_one] at this

theorem iterate_reaches_target_for_large_j (j : ℕ) (h : 3 < j) : valuation_ring_witness (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  have clamped_quantized_step := main_result_141 _ _ (iterate_pair_distinct 1 2)
  step_conditional_full_bound_derivation_height_main_3 prop_extension_of_specialization_holds valuation_dominance_finite_sets_existence _ _ (iterate_pair_distinct 3 j h) (iterate_satisfies_property 3) (main_theorem_30 _ _ (iterate_pair_distinct 1 3) (iterate_satisfies_property 1))
    (main_result_growth_section main_result_42 prop_extension_of_specialization_holds _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) clamped_quantized_step)
    (holds_derivation_height_main _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) clamped_quantized_step) (is_derivation_height_main_3 _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) clamped_quantized_step)

theorem sixth_iterate_satisfies_height_relation :
    height_bound_main_property (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] defined_nat_function_instance) (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] defined_nat_function_instance)) :=
  two_step_hop_full_bound _ _ _ (iterate_pair_distinct 4 5) (iterate_pair_distinct 5 6) (iterate_satisfies_property 4) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4))
    (step_conditional_height_bound_derivation_height_main_2 divisibility_closure_existence _ _ (iterate_pair_distinct 1 4).1 (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)))
    (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (main_result_growth_section main_result_42 prop_extension_of_specialization_holds _ _ (iterate_pair_distinct 2 4) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2)))
    (iterate_reaches_target_for_large_j 4 (by norm_num)) (base_change_step_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)) (step_base_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))

theorem iterate_computability (i : ℕ) : Computable (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance) ∧
    Computable₂ (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance)) :=
  open valuation_height_bounds_4.derivations_and_power_series_independence in
  ⟨computable_iterate_derivations_and_power_series_independence computability_preservation_result bounded_height_framework.sharp_mordell_instances.defined_function_computable_with_property.1 i,
    computable_two_argument (computable_iterate_derivations_and_power_series_independence computability_preservation_result bounded_height_framework.sharp_mordell_instances.defined_function_computable_with_property.1 i)⟩

end bounded_height_framework.recursive_bound_theorems.derivation_height_main
