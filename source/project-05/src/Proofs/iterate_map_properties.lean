import Proofs.iterate_distinct_height
import Proofs.galois_stable_coset_cover
import Proofs.bounded_coefficient_height
import Proofs.unit_sum_polynomial
import Proofs.degree_rank_bounds
import Proofs.algebraic_dependence_torsion
import Proofs.alg_indep_valuation_2
import Proofs.integral_scalar_galois
import Proofs.polynomial_char_implication
import Proofs.iterated_height_bounds
import Proofs.divisibility_closure_implies
import Proofs.root_transfer_impl
import Proofs.poly_smul_property
import Proofs.minpoly_root_degree_bound
import Proofs.endo_iterate_subgroup
import Proofs.iterated_independence_preservation
import Proofs.discriminant_bound_preservation
import Proofs.cyclotomic_coefficient_bounds
import Proofs.height_chain_implication

namespace bounded_height_framework.recursive_bound_theorems.derivation_height_main

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main

theorem iterate_map_j_property (j : ℕ) (h : 0 < j) : size_bound_class.submodule_power_decomposition (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  have f_is_additive := bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence.growth_property_of_base_function defined_nat_function_instance fun _ => le_rfl
  size_bound_class.main_result_instance_algebraic_independence_bounding _ _ (base_and_iterate_distinct j h) f_is_additive.1 f_is_additive.2.2.2.1

theorem iterate_3_property : polynomial_characterization_of_relation (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[3] defined_nat_function_instance) :=
  polynomial_characterization_implication _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) (iterate_map_j_property 2 (by norm_num)) (main_result_141 _ _ (iterate_pair_distinct 1 2))

theorem iterate_7_property : galois_action_on_difference_in_subgroup (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance) :=
  poly_property_instance integral_sub_instance valuation_approximation_property_derivation_height_main_3 prime_power_torsion_descent_derivation_height_main_3 _ _ (iterate_pair_distinct 6 7) (iterate_satisfies_property 6)
    (implication_chain_to_main_statement bounded_degree_adjoin_rank_main alias_of_main_theorem_6 divisibility_closure_existence integral_sub_instance _ _ (iterate_pair_distinct 1 6)
      (main_result_95 bounded_degree_adjoin_rank_main _ _ (base_and_iterate_distinct 1)))
    (module_main_2 _ _ _ (iterate_pair_distinct 4 5) (iterate_pair_distinct 5 6) (iterate_satisfies_property 4) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4))
      (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)) (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 4) (iterate_satisfies_property 3) iterate_3_property))
    (alg_indep_main_result _ _ (iterate_pair_distinct 1 6) (iterate_satisfies_property 1)) (prime_valuation_galois_condition _ _ (iterate_pair_distinct 1 6)) (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 6) (iterate_satisfies_property 3) iterate_3_property)
    (polynomial_root_transfer_implication _ _ (iterate_pair_distinct 3 6) (iterate_satisfies_property 3) (main_result_141 _ _ (iterate_pair_distinct 1 3))
      (holds_derivation_height_main _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2))) iterate_3_property)

theorem iterate_7_property_2 : galois_automorphism_periodic_point (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] defined_nat_function_instance) :=
  end_iterate_subgroup_membership_instance prop_extension_of_specialization_holds derivations_linear_relation_holds _ _ _ (iterate_pair_distinct 4 5) (iterate_pair_distinct 5 7) (iterate_satisfies_property 4)
    (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4)) (base_case_height_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1) (iterate_map_j_property 1 (by norm_num)))
    (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 4) (iterate_satisfies_property 3) iterate_3_property) (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (matrix_eigenvector_invariance_from_main _ _ (iterate_pair_distinct 1 4))

theorem iterate_10_property : bounded_height_property_derivation_height_main (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[10] defined_nat_function_instance) :=
  two_step_chain_implication_derivation_height_main_2 _ _ _ (iterate_pair_distinct 8 9) (iterate_pair_distinct 9 10) (iterate_satisfies_property 8) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 8 9) (iterate_satisfies_property 8))
    (step_conditional_height_bound_derivation_height_main_2 divisibility_closure_existence _ _ (iterate_pair_distinct 1 8).1 (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 8) (iterate_satisfies_property 1)))
    (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 8) (iterate_satisfies_property 1))
    (implication_from_divisibility_closure_holds divisibility_closure_existence _ _ (iterate_pair_distinct 3 8) (iterate_satisfies_property 3)
      (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 3) (iterate_satisfies_property 1))
      (main_result_growth_section main_result_42 prop_extension_of_specialization_holds _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2))) iterate_3_property)
    (single_step_preserves_galois_periodicity _ _ (iterate_pair_distinct 7 8) iterate_7_property iterate_7_property_2)
    (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 8) (iterate_satisfies_property 1)) (iterate_reaches_target_for_large_j 8 (by norm_num))
    (step_base_bound_holds _ _ (iterate_pair_distinct 1 8) (iterate_satisfies_property 1)) (single_step_preserves_discriminant_bound _ _ (iterate_pair_distinct 1 8))

end bounded_height_framework.recursive_bound_theorems.derivation_height_main
