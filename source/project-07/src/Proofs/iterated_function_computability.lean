module
public import Proofs.heights_valuations_kahler_3
public import Proofs.iterated_computability
public import Proofs.degree_bound_heights_valuations
public import Proofs.iterate_growth_height_bound

@[expose] public section

namespace valuation_height_bounds_4.graph_size_index_function
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_4.matrix_filtration_data

theorem growth_function_implication_chain_iterated_function_computability : heights_valuations_kahler.lift_implies_all_bounds := heights_valuations_kahler.main_theorem_17

theorem lift_degree_bound_transfer : heights_valuations_kahler.height_nonneg_and_iterate_bounds := heights_valuations_kahler.lift_degree_bound_main

theorem computable_and_opaque_property (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_a) (fibre : closure_under_diagonal_and_composition) :
    Computable iterated_function_six ∧ heights_valuations_kahler.polynomial_factorization_bound_heights_valuations_kahler iterated_function_six := by
  have f : unconditional_height_bound_implicit_height_bound_framework (iterated_99_composition^[1] ackermann_based_bound) :=
    (fibre _ _ (relation_between_iterates_iterated_function_computability e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computability_preserved_under_iteration c e.2.1 6, (heights_valuations_kahler.main_theorem_17 _ _ (relation_between_iterates_iterated_function_computability e.1 1 5 0)).1 f⟩

theorem iterate_seven_properties_hold {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (frames : height_bound_multivariable G G) (fibre : closure_under_diagonal_and_composition) :
    heights_valuations_kahler.fiber_count_bound_heights_valuations_kahler (iterated_99_composition^[7] G) ∧ heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler (iterated_99_composition^[7] G) := by
  have j₁ : level_relation 1 G (iterated_99_composition^[1] G) := relation_between_iterates_iterated_function_computability h 0 1 0
  have h_k1_bound : level_relation 5 (iterated_99_composition^[1] G) (iterated_99_composition^[7] G) := relation_between_iterates_iterated_function_computability h 1 5 1
  exact (heights_valuations_kahler.main_theorem_17 _ _ h_k1_bound).2 ((fibre _ _ j₁).2 frames)

theorem iterated_function_seven_computable_and_properties (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_b) (fibre : closure_under_diagonal_and_composition) :
    Computable iterated_function_seven ∧ heights_valuations_kahler.fiber_count_bound_heights_valuations_kahler iterated_function_seven ∧ heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler iterated_function_seven := by
  unfold iterated_function_seven
  exact ⟨computability_preserved_under_iteration c e.2.1 7, iterate_seven_properties_hold e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem existence_of_computable_integral_solution (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_a) (fibre : closure_under_diagonal_and_composition)
    (integral : Integral.lift_implies_all_bounds) : Computable iterated_function_six ∧ heights_valuations_kahler.polynomial_factorization_bound_heights_valuations_kahler iterated_function_six ∧
      Integral.integral_points_count_bound (iterated_function_six 0) ∧ Integral.scaling_height_bound_integral_point_heights_2 iterated_function_six ∧
        Integral.binary_form_representations_bound iterated_function_six :=
  existence_of_computable_sequence_with_integral_properties c e fibre heights_valuations_kahler.main_theorem_17 integral

theorem existence_of_computable_solution_with_extra (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_b) (fibre : closure_under_diagonal_and_composition)
    (integral : Integral.lift_implies_all_bounds) (cohomological_vanishing : collinear_cospherical_decomposition.lift_implies_all_bounds) : Computable iterated_function_seven ∧
      heights_valuations_kahler.fiber_count_bound_heights_valuations_kahler iterated_function_seven ∧ heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler iterated_function_seven ∧
      Integral.integral_points_field_count_bound iterated_function_seven ∧ Integral.form_solutions_number_field_bound iterated_function_seven ∧
      collinear_cospherical_decomposition.partition_property_g (iterated_function_seven 0) ∧ collinear_cospherical_decomposition.bounded_set_property_g (iterated_function_seven 0) :=
  existence_of_sequence_with_multiple_properties c e fibre heights_valuations_kahler.main_theorem_17 integral cohomological_vanishing

end valuation_height_bounds_4.graph_size_index_function
