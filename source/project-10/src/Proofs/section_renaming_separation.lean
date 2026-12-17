import Proofs.approximation_framework
import Proofs.encoding_approx_entropy
import Proofs.shifted_exp_prime_count

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

private theorem section_distinct_iff_pointwise {σ : Type} (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (ω : product_finite_type) :
    (loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, transformed_process g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem measure_bound_implies {σ : Type} [Fintype σ] (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (π : ℝ)
    (h : well_typed_assignment.real {ω | loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : twisted_all_steps_in_complement (transformed_process g Z) Z' π := by
  unfold twisted_all_steps_in_complement probability_x
  have e : {ω | ∃ α, transformed_process g Z α ω ≠ Z' α ω} = {ω | loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (section_distinct_iff_pointwise g Z Z' ω).symm
  rw [e]
  exact h

theorem renaming_exists_with_dependency_bound_holds : renaming_exists_with_dependency_bound := by
  intro σ _ Z Z' I π morphism_evaluation_at_points hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => funext fun α => morphism_evaluation_at_points α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => funext fun α => hZ' α e
  have m := loc_implies_measurable_measure_minkowski_constructions_2 (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := loc_implies_measurable_measure_minkowski_constructions_2 (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (C_measure_equals Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (C_measure_equals Z') := pushforward_preserves_probability_measure m'
  obtain ⟨g, hg, hoff⟩ := probabilistic_independence_bounds.approximate_renaming d d' (ε := π) fun A => by
    have := total_variation_bounds_set_diff (C_measure_equals Z) (C_measure_equals Z') A
    unfold C_measure_equals at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, measure_bound_implies g Z Z' π hoff⟩

theorem renaming_exists_local_holds : renaming_exists_local := by
  intro σ _ Z Z' π morphism_evaluation_at_points hZ' hπ
  obtain ⟨g, hg⟩ := exists_approximating_function (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points) (probabilistic_independence_bounds.Loc.Sub_prod hZ')
  exact ⟨g, measure_bound_implies g Z Z' π (hg.trans hπ)⟩

theorem composition_of_relations_via_group_element_holds : composition_of_relations_via_group_element := by
  intro σ _ Z Z' z π π' morphism_evaluation_at_points hZ'
  have m := loc_implies_measurable_measure_minkowski_constructions_2 (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points.1)
  have m' := loc_implies_measurable_measure_minkowski_constructions_2 (probabilistic_independence_bounds.Loc.Sub_prod hZ'.1)
  haveI : IsProbabilityMeasure (C_measure_equals Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (C_measure_equals Z') := pushforward_preserves_probability_measure m'
  have ht : total_variation_distance (C_measure_equals Z) (C_measure_equals Z') ≤ π + π' := by
    refine (total_variation_triangle (C_measure_equals Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) (C_measure_equals Z')).trans ?_
    rw [total_variation_symm (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) (C_measure_equals Z')]
    exact add_le_add morphism_evaluation_at_points.2 hZ'.2
  exact renaming_exists_local_holds Z Z' (π + π') morphism_evaluation_at_points.1 hZ'.1 ht

theorem single_variable_separation_bound_holds : single_variable_separation_bound := by
  intro X x π hX hx
  have relative_measure_of_cell_submodule := growth_sequence_moments.is_local_probabilistic_independence_bounds_2 x
  have m0 := loc_implies_measurable_measure_minkowski_constructions_2 relative_measure_of_cell_submodule
  have extended_sum_with_sigma := loc_implies_measurable_measure_minkowski_constructions_2 hX.1
  haveI : IsProbabilityMeasure (well_typed_assignment.map (probabilistic_independence_bounds.shifted_exp_index x 0)) := pushforward_preserves_probability_measure m0
  haveI : IsProbabilityMeasure (well_typed_assignment.map X) := pushforward_preserves_probability_measure extended_sum_with_sigma
  obtain ⟨g, hg⟩ := exists_approximating_function relative_measure_of_cell_submodule hX.1
  refine ⟨g, ?_⟩
  have ht : total_variation_distance (well_typed_assignment.map (probabilistic_independence_bounds.shifted_exp_index x 0)) (well_typed_assignment.map X) ≤ π := by
    refine (total_variation_triangle _ (eventually_height_and_prime_bounds_3 x) _).trans ?_
    rw [total_variation_symm (eventually_height_and_prime_bounds_3 x) (well_typed_assignment.map X)]
    linarith [growth_sequence_moments.normalized_eval_nonpositive_for_nonneg_z hx, hX.2]
  exact hg.trans ht

end bounded_height_framework.E.tree_node_tree_pullback_submodule
