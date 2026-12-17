import Proofs.approximation_framework
import Proofs.encoding_approx_entropy
import Proofs.growth_sequence_moments

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

private theorem section_distinct_iff_pointwise {σ : Type} (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (ω : saturation_set) :
    (loc_action g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, transformed_process g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem measure_bound_implies {σ : Type} [Fintype σ] (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (π : ℝ)
    (h : e7_structure.real {ω | loc_action g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : bounded_prime_predicate (transformed_process g Z) Z' π := by
  unfold bounded_prime_predicate probability_x
  have e : {ω | ∃ α, transformed_process g Z α ω ≠ Z' α ω} = {ω | loc_action g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (section_distinct_iff_pointwise g Z Z' ω).symm
  rw [e]
  exact h

theorem renaming_exists_with_dependency_bound_holds : renaming_exists_with_dependency_bound := by
  intro σ _ Z Z' I π one_point_weighted_sum_probabilistic_independence_bounds hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => funext fun α => one_point_weighted_sum_probabilistic_independence_bounds α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => funext fun α => hZ' α e
  have m := loc_implies_measurable_measure_minkowski_constructions_3 (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := loc_implies_measurable_measure_minkowski_constructions_3 (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (measure_m_equals_opaque_constant Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (measure_m_equals_opaque_constant Z') := pushforward_preserves_probability_measure m'
  obtain ⟨g, hg, hoff⟩ := probabilistic_independence_bounds.approximate_renaming_dependent d d' (ε := π) fun A => by
    have := abs_real_diff_le_total_variation (measure_m_equals_opaque_constant Z) (measure_m_equals_opaque_constant Z') A
    unfold measure_m_equals_opaque_constant at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, measure_bound_implies g Z Z' π hoff⟩

theorem renaming_exists_local_holds : renaming_exists_local := by
  intro σ _ Z Z' π one_point_weighted_sum_probabilistic_independence_bounds hZ' hπ
  obtain ⟨g, hg⟩ := exists_approximating_function_bounded_by_tv (probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds) (probabilistic_independence_bounds.Loc.iInf_mem_x hZ')
  exact ⟨g, measure_bound_implies g Z Z' π (hg.trans hπ)⟩

theorem composition_of_relations_via_group_element_holds : composition_of_relations_via_group_element := by
  intro σ _ Z Z' z π π' one_point_weighted_sum_probabilistic_independence_bounds hZ'
  have m := loc_implies_measurable_measure_minkowski_constructions_3 (probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds.1)
  have m' := loc_implies_measurable_measure_minkowski_constructions_3 (probabilistic_independence_bounds.Loc.iInf_mem_x hZ'.1)
  haveI : IsProbabilityMeasure (measure_m_equals_opaque_constant Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (measure_m_equals_opaque_constant Z') := pushforward_preserves_probability_measure m'
  have ht : trace_sequence (measure_m_equals_opaque_constant Z) (measure_m_equals_opaque_constant Z') ≤ π + π' := by
    refine (total_variation_triangle_inequality (measure_m_equals_opaque_constant Z) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)) (measure_m_equals_opaque_constant Z')).trans ?_
    rw [divergence_symmetric (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)) (measure_m_equals_opaque_constant Z')]
    exact add_le_add one_point_weighted_sum_probabilistic_independence_bounds.2 hZ'.2
  exact renaming_exists_local_holds Z Z' (π + π') one_point_weighted_sum_probabilistic_independence_bounds.1 hZ'.1 ht

theorem single_variable_separation_bound_holds : single_variable_separation_bound := by
  intro X x π hX hx
  have p_adic_prime_nonzero := growth_sequence_moments.is_local_probabilistic_independence_bounds_2 x
  have m0 := loc_implies_measurable_measure_minkowski_constructions_3 p_adic_prime_nonzero
  have extended_sum_with_sigma := loc_implies_measurable_measure_minkowski_constructions_3 hX.1
  haveI : IsProbabilityMeasure (e7_structure.map (probabilistic_independence_bounds.shifted_index_map x 0)) := pushforward_preserves_probability_measure m0
  haveI : IsProbabilityMeasure (e7_structure.map X) := pushforward_preserves_probability_measure extended_sum_with_sigma
  obtain ⟨g, hg⟩ := exists_approximating_function_bounded_by_tv p_adic_prime_nonzero hX.1
  refine ⟨g, ?_⟩
  have ht : trace_sequence (e7_structure.map (probabilistic_independence_bounds.shifted_index_map x 0)) (e7_structure.map X) ≤ π := by
    refine (total_variation_triangle_inequality _ (uniform_measure_on_symmetric_interval x) _).trans ?_
    rw [divergence_symmetric (uniform_measure_on_symmetric_interval x) (e7_structure.map X)]
    linarith [growth_sequence_moments.map_bound_nonpositive hx, hX.2]
  exact hg.trans ht

end bounded_height_framework.E.tree_node_tree_pullback_submodule
