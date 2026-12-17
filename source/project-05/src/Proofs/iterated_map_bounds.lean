import Proofs.iterate_distinct_height
import Proofs.height_bound_good_basis
import Proofs.bounded_degree_root_set
import Proofs.bounded_coefficient_height
import Proofs.growing_function_iteration
import Proofs.inductive_growth_preservation
import Proofs.iterate_approximation_log_bound
import Proofs.derivations_valuation_ring
import Proofs.minor_nonvanishing_approx
import Proofs.iterate_growth_bounds_3
import Proofs.valuation_ring_homomorphism_2
import Proofs.valuation_growth_estimates
import Proofs.polynomial_height_bound
import Proofs.derivation_expansion_formula
import Proofs.valuation_goodness_growth
import Proofs.derivation_frame_decomposition
import Proofs.derivation_eval_vector

namespace bounded_height_framework.recursive_bound_theorems.derivation_height_main

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main

theorem iterated_map_two_step_property : algebraic_dependence_transfer_derivation_height_main (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[2] defined_nat_function_instance) :=
  have f_is_additive := bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence.growth_property_of_base_function defined_nat_function_instance fun _ => le_rfl
  base_case_height_bound_holds _ _ (iterate_pair_distinct 1 2) (iterate_satisfies_property 1) (size_bound_class.main_result_instance_algebraic_independence_bounding _ _ (base_and_iterate_distinct 1) f_is_additive.1 f_is_additive.2.2.2.1)

theorem iterated_map_j_gt_4_property (j : ℕ) (h : 4 < j) : homogeneous_sum_bound (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  instance_derivation_height_main _ _ (iterate_pair_distinct 4 j h) (iterate_satisfies_property 4) (main_result_78 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (main_result_108 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (valuation_ring_nonvanishing_double_step _ _ _ (iterate_pair_distinct 2 3) (iterate_pair_distinct 3 4) (iterate_satisfies_property 2) iterated_map_two_step_property (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2)))

theorem iterated_map_j_gt_4_property2 (j : ℕ) (h : 4 < j) : sup_log_sum_bound (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  main_theorem_derivation_height_main _ _ (iterate_pair_distinct 4 j h) (iterate_satisfies_property 4) (main_result_78 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (main_result_108 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (is_derivation_height_main_2 _ _ _ (iterate_pair_distinct 2 3) (iterate_pair_distinct 3 4) (iterate_satisfies_property 2) iterated_map_two_step_property (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2)))

theorem iterated_map_seven_properties : single_poly_height_bound (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance) (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance)) ∧
    multi_poly_height_bound (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance) (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance)) :=
  conjunction_single_multi_poly_height_bound _ _ (iterate_pair_distinct 6 7) (iterate_satisfies_property 6) (namespace_instance_derivation_height_main _ _ (iterate_pair_distinct 1 6) (iterate_satisfies_property 1))
    (inductive_step_instance main_theorem_basis_existence _ _ (iterate_pair_distinct 1 6).1 (iterate_satisfies_property 1) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 6) (iterate_satisfies_property 1)))
    (iterated_map_j_gt_4_property 6 (by norm_num)) (iterated_map_j_gt_4_property2 6 (by norm_num))
    (radical_ideal_sum_bound_from_conditions _ _ (iterate_pair_distinct 5 6) (iterate_satisfies_property 5) (main_result_108 _ _ (iterate_pair_distinct 1 5) (iterate_satisfies_property 1))
      (iterated_map_j_gt_4_property2 5 (by norm_num)))
    (conditional_implication_from_triple_closure_derivation_height_main_3 derivation_triple_closure_property_derivation_height_main_2 _ _ (growth_function_transfer_property_derivation_height_main_3 defined_nat_function_instance _
      ⟨poly_house_condition_for_nat_function, fun b => poly_house_condition_for_nat_function.iterate_f_omega_monotone 4 2 b⟩
      bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence.growth_property_of_base_function Field.main_result_90 bounded_height_framework.sharp_mordell_instances.auxiliary_height_bound_multivariable_applied))

theorem iterate_seven_preserves_property_with_bound :
    place_sum_height_bound (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance) (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance)) :=
  triple_relation_implies_approximation_bound (is_derivation_height_main_4 divisibility_closure_existence main_theorem_basis_existence) _ _ _ (iterate_pair_distinct 5 6) (iterate_pair_distinct 6 7) (iterate_satisfies_property 5)
    (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 5 6) (iterate_satisfies_property 5))
    (step_conditional_height_bound_derivation_height_main_2 divisibility_closure_existence _ _ (iterate_pair_distinct 1 5).1 (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 5) (iterate_satisfies_property 1)))
    (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 5) (iterate_satisfies_property 1)) (iterate_reaches_target_for_large_j 5 (by norm_num))
    (step_base_bound_holds _ _ (iterate_pair_distinct 1 5) (iterate_satisfies_property 1)) (namespace_instance_derivation_height_main _ _ (iterate_pair_distinct 1 5) (iterate_satisfies_property 1))
    (iterated_map_j_gt_4_property 5 (by norm_num))

theorem multivariate_polynomial_bound_prop_holds : multivariate_polynomial_bound_prop := multivariate_polynomial_bound_from_basis_existence main_theorem_basis_existence

end bounded_height_framework.recursive_bound_theorems.derivation_height_main
