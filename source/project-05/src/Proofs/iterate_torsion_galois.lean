import Proofs.derivation_height_conditions
import Proofs.iterated_property_bounds
import Proofs.iterated_ackermann_bound

namespace bounded_height_framework.iterate_ackermann_properties

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main

theorem prodLift_x (j b : ℕ) : bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance b ≤ ack (12 + j) (b + 5) := by
  have boolean_component_weight : defined_nat_function_instance = bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq) := rfl
  rw [boolean_component_weight, ← Function.iterate_add_apply]
  refine (iterate_iterate_ack_bound tower_bound_bounded_by_iterated_ack4 _ b).trans ((iterate_ack_bound_algebraic_independence_bounding _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem iterate_well_founded_relation (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    level_relation 1 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance) fun b => ack j (b + 5) :=
  ⟨(iterate_pair_distinct i (i + 1) i.lt_succ_self).1, fun b => ((iterate_pair_distinct i (i + 1) i.lt_succ_self).2 b).trans
    ((prodLift_x (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure composite_hypothesis_structure_bivariate_transcendence_valuation : Prop where
  frobenius : implication_chain_single_step
  torsion : transitive_property_chain
  good : single_step_property_transfer
  place : single_step_property_transfer_alt
  retraction : multi_hypothesis_property_transfer
  conjugate : main_implication_to_polynomial_condition
  system_eval_scaled : polynomial_to_integer_condition_transfer
  cond_implication_b : three_step_chain_to_final_property

variable (s : composite_hypothesis_structure_bivariate_transcendence_valuation)
include s

theorem iterate_gt5_satisfies_torsion_finite_set (j : ℕ) (h : 5 < j := by norm_num) : def_derivation_height_main_4 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  s.torsion _ _ _ (iterate_pair_distinct 4 5) (iterate_pair_distinct 5 j h) (iterate_satisfies_property 4) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4))
    (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1)) (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 4) (iterate_satisfies_property 3) iterate_3_property)

theorem iterate_gt6_satisfies_valuation_subring_condition (j : ℕ) (h : 6 < j := by norm_num) : def_derivation_height_main_5 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) :=
  s.good _ _ (iterate_pair_distinct 6 j h) (iterate_satisfies_property 6) (iterate_gt5_satisfies_torsion_finite_set s 6)

theorem iterate_8_satisfies_galois_descent : polynomial_galois_descent_condition (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[8] defined_nat_function_instance) :=
  s.conjugate integral_sub_instance valuation_approximation_property_derivation_height_main_3 prime_power_torsion_descent_derivation_height_main_3 _ _ (iterate_pair_distinct 7 8) (iterate_satisfies_property 7)
    (s.frobenius bounded_degree_adjoin_rank_main alias_of_main_theorem_6 divisibility_closure_existence integral_sub_instance _ _ (iterate_pair_distinct 1 7)
      (main_result_95 bounded_degree_adjoin_rank_main _ _ (base_and_iterate_distinct 1)))
    (iterate_gt5_satisfies_torsion_finite_set s 7) (iterate_gt6_satisfies_valuation_subring_condition s 7) (s.place _ _ (iterate_pair_distinct 2 7) (prime_valuation_galois_condition _ _ (iterate_pair_distinct 1 2)))
    (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 7) (iterate_satisfies_property 3) iterate_3_property)
    (s.retraction _ _ (iterate_pair_distinct 3 7) (iterate_satisfies_property 3) (main_result_141 _ _ (iterate_pair_distinct 1 3))
      (holds_derivation_height_main _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2))) iterate_3_property)

omit s in
theorem iterate_7_property_2 : galois_automorphism_periodic_point (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[8] defined_nat_function_instance) :=
  end_iterate_subgroup_membership_instance prop_extension_of_specialization_holds derivations_linear_relation_holds _ _ _ (iterate_pair_distinct 4 5) (iterate_pair_distinct 5 8) (iterate_satisfies_property 4)
    (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 4 5) (iterate_satisfies_property 4)) (base_case_height_bound_holds _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1) (iterate_map_j_property 1 (by norm_num)))
    (implication_to_derivation_height_main_9 _ _ (iterate_pair_distinct 3 4) (iterate_satisfies_property 3) iterate_3_property) (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 4) (iterate_satisfies_property 1))
    (matrix_eigenvector_invariance_from_main _ _ (iterate_pair_distinct 1 4))

theorem iterate_10_implies_sequence_property {A : ℕ → ℕ} (h : level_relation 1 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[10] defined_nat_function_instance) A) : bounded_height_solution_existence_derivation_height_main A :=
  s.cond_implication_b integral_sub_instance _ _ _ (iterate_pair_distinct 9 10) h (iterate_satisfies_property 9) (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 9 10) (iterate_satisfies_property 9))
    (step_conditional_height_bound_derivation_height_main_2 divisibility_closure_existence _ _ (iterate_pair_distinct 1 9).1 (step_base_height_bound_derivation_height_main_2 _ _ (iterate_pair_distinct 1 9) (iterate_satisfies_property 1)))
    (single_step_preserves_independence_result _ _ (iterate_pair_distinct 1 9) (iterate_satisfies_property 1))
    (implication_from_divisibility_closure_holds divisibility_closure_existence _ _ (iterate_pair_distinct 3 9) (iterate_satisfies_property 3)
      (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 3) (iterate_satisfies_property 1))
      (main_result_growth_section main_result_42 prop_extension_of_specialization_holds _ _ (iterate_pair_distinct 2 3) (iterate_satisfies_property 2) (main_result_141 _ _ (iterate_pair_distinct 1 2))) iterate_3_property)
    (s.system_eval_scaled _ _ (iterate_pair_distinct 8 9) (iterate_8_satisfies_galois_descent s) iterate_7_property_2)
    (main_result_step_conditional (main_theorem_assembly_derivation_height_main derivation_vanishing_from_frame_span) _ _ (iterate_pair_distinct 1 9) (iterate_satisfies_property 1)) (iterate_reaches_target_for_large_j 9 (by norm_num))
    (base_change_step_bound_holds _ _ (iterate_pair_distinct 1 9) (iterate_satisfies_property 1)) (iterate_gt6_satisfies_valuation_subring_condition s 9) (step_base_bound_holds _ _ (iterate_pair_distinct 1 9) (iterate_satisfies_property 1))
    (single_step_preserves_discriminant_bound _ _ (iterate_pair_distinct 1 9))

end bounded_height_framework.iterate_ackermann_properties
