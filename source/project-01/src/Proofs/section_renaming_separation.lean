import Proofs.approximation_framework
import Proofs.encoding_approx_entropy
import Proofs.shifted_exp_prime_count

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

private theorem section_distinct_iff_pointwise {σ : Type} (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (ω : product_finite_type) :
    (loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, transformed_process g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem measure_bound_implies {σ : Type} [Fintype σ] (g : exists_renaming_subgroup) (Z Z' : σ → integer_valued_function) (π : ℝ)
    (h : homogeneous_prime_annihilator.real {ω | loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : exists_nonvanishing_homogeneous (transformed_process g Z) Z' π := by
  unfold exists_nonvanishing_homogeneous probability_x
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
  haveI : IsProbabilityMeasure (ad_equiv_t_scalar_action Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (ad_equiv_t_scalar_action Z') := pushforward_preserves_probability_measure m'
  obtain ⟨g, hg, hoff⟩ := probabilistic_independence_bounds.approximate_renaming d d' (ε := π) fun A => by
    have := total_variation_bounds_set_diff (ad_equiv_t_scalar_action Z) (ad_equiv_t_scalar_action Z') A
    unfold ad_equiv_t_scalar_action at this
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
  haveI : IsProbabilityMeasure (ad_equiv_t_scalar_action Z) := pushforward_preserves_probability_measure m
  haveI : IsProbabilityMeasure (ad_equiv_t_scalar_action Z') := pushforward_preserves_probability_measure m'
  have ht : commute_with_ring_hom (ad_equiv_t_scalar_action Z) (ad_equiv_t_scalar_action Z') ≤ π + π' := by
    refine (total_variation_triangle (ad_equiv_t_scalar_action Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) (ad_equiv_t_scalar_action Z')).trans ?_
    rw [total_variation_symm (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) (ad_equiv_t_scalar_action Z')]
    exact add_le_add morphism_evaluation_at_points.2 hZ'.2
  exact renaming_exists_local_holds Z Z' (π + π') morphism_evaluation_at_points.1 hZ'.1 ht

theorem single_variable_separation_bound_holds : single_variable_separation_bound := by
  intro X x π hX hx
  have integral_operator_analytic := growth_sequence_moments.is_local_probabilistic_independence_bounds_2 x
  have m0 := loc_implies_measurable_measure_minkowski_constructions_2 integral_operator_analytic
  have zero_constant_coeff_in_span_vars := loc_implies_measurable_measure_minkowski_constructions_2 hX.1
  haveI : IsProbabilityMeasure (homogeneous_prime_annihilator.map (probabilistic_independence_bounds.shifted_exp_index x 0)) := pushforward_preserves_probability_measure m0
  haveI : IsProbabilityMeasure (homogeneous_prime_annihilator.map X) := pushforward_preserves_probability_measure zero_constant_coeff_in_span_vars
  obtain ⟨g, hg⟩ := exists_approximating_function integral_operator_analytic hX.1
  refine ⟨g, ?_⟩
  have ht : commute_with_ring_hom (homogeneous_prime_annihilator.map (probabilistic_independence_bounds.shifted_exp_index x 0)) (homogeneous_prime_annihilator.map X) ≤ π := by
    refine (total_variation_triangle _ (eventually_height_and_prime_bounds_3 x) _).trans ?_
    rw [total_variation_symm (eventually_height_and_prime_bounds_3 x) (homogeneous_prime_annihilator.map X)]
    linarith [growth_sequence_moments.normalized_eval_nonpositive_for_nonneg_z hx, hX.2]
  exact hg.trans ht

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
