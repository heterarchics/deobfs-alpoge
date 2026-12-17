module
public import Proofs.integral_point_height_bounds
public import Proofs.ramsey_height_bounds
public import Proofs.strong_growth_ackermann_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace valuation_height_bounds_4.graph_size_index_function
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_4.matrix_filtration_data

def iterated_function_six : ℕ → ℕ := iterated_99_composition^[6] ackermann_based_bound

def iterated_function_seven : ℕ → ℕ := iterated_99_composition^[7] iterated_ackermann_composition

def closure_under_diagonal_and_composition : Prop := ∀ G G' : ℕ → ℕ, level_relation 1 G G' →
  ((auxiliary_height_bound_multivariable G fun g d => G (g + d)) → unconditional_height_bound_implicit_height_bound_framework G') ∧ (height_bound_multivariable G G → degree_constrained_height_bound G')

theorem good_function_iterate_is_good {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (growth_hierarchy_axioms_holds _ (good_function_iterate_is_good h i)).2.2.1

theorem relation_between_iterates_iterated_function_computability {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (i k j : ℕ) : level_relation k (iterated_99_composition^[i] G) (iterated_99_composition^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (growth_hierarchy_axioms_holds _ (good_function_iterate_is_good h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computability_preserved_under_iteration (c : computability_preservation_algebraic_independence_bounding) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (iterated_99_composition^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computability_preserved_under_iteration c h i)

theorem existence_of_computable_sequence_with_integral_properties (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_a) (fibre : closure_under_diagonal_and_composition) (forall_transfer : heights_valuations_kahler.lift_implies_all_bounds)
    (integral : Integral.lift_implies_all_bounds) : Computable iterated_function_six ∧ heights_valuations_kahler.polynomial_factorization_bound_heights_valuations_kahler iterated_function_six ∧
      Integral.integral_points_count_bound (iterated_function_six 0) ∧ Integral.scaling_height_bound_integral_point_heights_2 iterated_function_six ∧ Integral.binary_form_representations_bound iterated_function_six := by
  have f : unconditional_height_bound_implicit_height_bound_framework (iterated_99_composition^[1] ackermann_based_bound) :=
    (fibre _ _ (relation_between_iterates_iterated_function_computability e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computability_preserved_under_iteration c e.2.1 6, (forall_transfer _ _ (relation_between_iterates_iterated_function_computability e.1 1 5 0)).1 f,
    (integral _ _ (relation_between_iterates_iterated_function_computability e.1 1 1 4)).1 f⟩

theorem iterated_map_preserves_properties {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (frames : height_bound_multivariable G G) (fibre : closure_under_diagonal_and_composition)
    (forall_transfer : heights_valuations_kahler.lift_implies_all_bounds) (integral : Integral.lift_implies_all_bounds) (cohomological_vanishing : collinear_cospherical_decomposition.lift_implies_all_bounds) :
    heights_valuations_kahler.fiber_count_bound_heights_valuations_kahler (iterated_99_composition^[7] G) ∧ heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler (iterated_99_composition^[7] G) ∧
      Integral.integral_points_field_count_bound (iterated_99_composition^[7] G) ∧ Integral.form_solutions_number_field_bound (iterated_99_composition^[7] G) ∧
      collinear_cospherical_decomposition.partition_property_g (iterated_99_composition^[7] G 0) ∧ collinear_cospherical_decomposition.bounded_set_property_g (iterated_99_composition^[7] G 0) := by
  have j₁ : level_relation 1 G (iterated_99_composition^[1] G) := relation_between_iterates_iterated_function_computability h 0 1 0
  have h_level_rel : level_relation 1 G (iterated_99_composition^[6] G) := relation_between_iterates_iterated_function_computability h 0 1 5
  have h_coord_height : level_relation 5 (iterated_99_composition^[1] G) (iterated_99_composition^[6] G) := relation_between_iterates_iterated_function_computability h 1 5 0
  have h_k1_bound : level_relation 5 (iterated_99_composition^[1] G) (iterated_99_composition^[7] G) := relation_between_iterates_iterated_function_computability h 1 5 1
  have h_iterate_level_rel : level_relation 1 (iterated_99_composition^[6] G) (iterated_99_composition^[7] G) := relation_between_iterates_iterated_function_computability h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ h_level_rel).2 frames
  have c₆ := (forall_transfer _ _ h_coord_height).2 f₁
  have c7_nonneg := (forall_transfer _ _ h_k1_bound).2 f₁
  have i₇ := integral _ _ h_iterate_level_rel
  exact ⟨c7_nonneg.1, c7_nonneg.2, i₇.2.1 f₆, i₇.2.2 c₆.2, cohomological_vanishing _ _ h_iterate_level_rel f₆ c₆.1 c₆.2⟩

theorem existence_of_sequence_with_multiple_properties (c : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_b) (fibre : closure_under_diagonal_and_composition) (forall_transfer : heights_valuations_kahler.lift_implies_all_bounds)
    (integral : Integral.lift_implies_all_bounds) (cohomological_vanishing : collinear_cospherical_decomposition.lift_implies_all_bounds) : Computable iterated_function_seven ∧
      heights_valuations_kahler.fiber_count_bound_heights_valuations_kahler iterated_function_seven ∧ heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler iterated_function_seven ∧
      Integral.integral_points_field_count_bound iterated_function_seven ∧ Integral.form_solutions_number_field_bound iterated_function_seven ∧
      collinear_cospherical_decomposition.partition_property_g (iterated_function_seven 0) ∧ collinear_cospherical_decomposition.bounded_set_property_g (iterated_function_seven 0) := by
  unfold iterated_function_seven
  exact ⟨computability_preserved_under_iteration c e.2.1 7, iterated_map_preserves_properties e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre forall_transfer integral cohomological_vanishing⟩

end valuation_height_bounds_4.graph_size_index_function
