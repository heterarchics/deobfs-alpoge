import Proofs.iterate_height_bound_2
import Proofs.iterate_torsion_galois

namespace abelian_variety_computability

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main

theorem ackermann17_additive_height_bound : height_bound_statement_abelian_variety_computability (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  namespace_holds_abelian_variety_computability_2 blowup_cover_main (group_law_structure_exists_derivation_height_main_2 addition_law_exists_on_variety dual_number_derivation_framework multivariate_polynomial_separation_instance) _ _ (bounded_height_framework.iterate_ackermann_properties.iterate_well_founded_relation 4 17)
    (coefficient_bound_from_domination_statement _ _ (iterate_pair_distinct 1 4) (main_result_106 _ _ (base_and_iterate_distinct 1))) height_bound_or_subgroup_for_iterated_function

end abelian_variety_computability

namespace bounded_height_framework.recursive_bound_theorems.derivation_height_main

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main

theorem ackermann18_additive_height_bound : height_bound_main_property (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  two_step_hop_full_bound _ _ _ (iterate_pair_distinct 4 5) (bounded_height_framework.iterate_ackermann_properties.iterate_well_founded_relation 5 18) (iterate_satisfies_property 4) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4))
    (step_conditional_height_bound_derivation_height_main_2 divisibility_closure_existence _ _ (iterate_pair_distinct 1 4).1 (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)))
    (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (main_result_growth_section main_result_42 prop_extension_of_specialization_holds _ _ (iterate_pair_distinct 2 4) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2)))
    (iterate_reaches_target_for_large_j 4 (by norm_num)) (base_change_step_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)) (step_base_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))

end bounded_height_framework.recursive_bound_theorems.derivation_height_main
