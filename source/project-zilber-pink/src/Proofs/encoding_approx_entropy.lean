import Proofs.approximation_framework

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

theorem pushforward_preserves_probability_measure {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem transformed_measure_is_probability {σ : Type} [Fintype σ] {Z : σ → integer_valued_function} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (measure_m_equals_opaque_constant Z) :=
  pushforward_preserves_probability_measure (measurable_indexed_local_process l)

theorem restated_encoding_approximation_entropy_2 : approximation_embedding_invariance := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_indexed_local_process h.1
  have h1 : measure_m_equals_opaque_constant (Z ∘ e) = (measure_m_equals_opaque_constant Z).map (fun x b => x (e b)) := by
    unfold measure_m_equals_opaque_constant
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => uniform_measure_on_symmetric_interval ((z ∘ e) b)) =
      (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)).map (fun x b => x (e b)) :=
    (pi_measure_map_embedding_pi_measure_box_3 (fun α => uniform_measure_on_symmetric_interval (z α)) e).symm
  rw [h1, h2]
  have := transformed_measure_is_probability h.1
  exact (total_variation_map_leq _ _ _).trans h.2

theorem restated_encoding_approximation_entropy_3 : approximation_componentwise := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_indexed_local_process h.1
  have h1 : e7_structure.map (Z α) = (measure_m_equals_opaque_constant Z).map (fun x => x α) := by
    unfold measure_m_equals_opaque_constant
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : uniform_measure_on_symmetric_interval (z α) = (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => uniform_measure_on_symmetric_interval (z α)) α).map_eq).symm
  rw [h1, h2]
  have := transformed_measure_is_probability h.1
  exact (total_variation_map_leq _ _ _).trans h.2

theorem restated_encoding_approximation_entropy_4 : approximation_group_action_invariance := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).loc_action g, ?_⟩
  have e : measure_m_equals_opaque_constant (transformed_process g Z) = measure_m_equals_opaque_constant Z := by
    have h' := Measure.map_map (μ := e7_structure) (measurable_indexed_local_process h.1) (group_action_measurable g⁻¹)
    rw [measure_invariant_under_group] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem restated_encoding_approximation_entropy_5 : approximation_additivity_approximation_framework := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := transformed_measure_is_probability h.1
  have := transformed_measure_is_probability l'
  have h1 : trace_sequence (measure_m_equals_opaque_constant Z') (measure_m_equals_opaque_constant Z) ≤ π' := by
    refine (map_total_variation_leq_disagreement_prob (probabilistic_independence_bounds.Loc.iInf_mem_x l') (probabilistic_independence_bounds.Loc.iInf_mem_x h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := total_variation_triangle_inequality (measure_m_equals_opaque_constant Z') (measure_m_equals_opaque_constant Z) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α))
  linarith [h.2]

end bounded_height_framework.E.tree_node_tree_pullback_submodule
