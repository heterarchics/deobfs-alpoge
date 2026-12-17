import Proofs.approximation_framework
import Proofs.pi_measure_box_reindex

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

theorem approximation_polynomial_compatibility_encoding_approximation_entropy : approximation_polynomial_compatibility_approximation_framework := by
  intro σ τ _ Z Z' π h f
  unfold twisted_all_steps_in_complement at h ⊢
  refine le_trans (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem probability_tail_bound_encoding_approximation_entropy : probability_tail_bound_approximation_framework := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := total_variation_bounds_set_diff (pair_type_of_A_F.map X) (eventually_height_and_prime_bounds_3 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 hl) MeasurableSet.of_discrete,
      measureReal_def (eventually_height_and_prime_bounds_3 _),
    pi_measure_box.uniform_on_box_complement_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem closeness_symmetric_encoding_approximation_entropy : closeness_symmetric_approximation_framework := by
  intro σ _ Z Z' π h
  unfold twisted_all_steps_in_complement at h ⊢
  refine le_trans (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem additivity_of_partition_condition_transitive : additivity_of_partition_condition := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold twisted_all_steps_in_complement at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (entropy_asymptotic_bounds.prob_mono_modular_update_probability
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := pair_type_of_A_F) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem encoding_monotone_in_cost_proof : monotonicity_of_entropy_bound_approximation_framework := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end bounded_height_framework.E.tree_node_tree_pullback_submodule
