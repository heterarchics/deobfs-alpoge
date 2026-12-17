import Proofs.approximation_framework

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

theorem pushforward_preserves_probability_measure {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem weighted_sum_is_probability_measure {σ : Type} [Fintype σ] {Z : σ → integer_valued_function} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (ad_equiv_t_scalar_action Z) :=
  pushforward_preserves_probability_measure (measurable_locally_constant_family l)

theorem restated_encoding_approximation_entropy_2 : approximation_embedding_invariance := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_locally_constant_family h.1
  have h1 : ad_equiv_t_scalar_action (Z ∘ e) = (ad_equiv_t_scalar_action Z).map (fun x b => x (e b)) := by
    unfold ad_equiv_t_scalar_action
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => eventually_height_and_prime_bounds_3 ((z ∘ e) b)) =
      (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).map (fun x b => x (e b)) :=
    (pi_measure_map_embedding_pi_measure_box_2 (fun α => eventually_height_and_prime_bounds_3 (z α)) e).symm
  rw [h1, h2]
  have := weighted_sum_is_probability_measure h.1
  exact (total_variation_map_le _ _ _).trans h.2

theorem restated_encoding_approximation_entropy_3 : approximation_componentwise := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_locally_constant_family h.1
  have h1 : homogeneous_prime_annihilator.map (Z α) = (ad_equiv_t_scalar_action Z).map (fun x => x α) := by
    unfold ad_equiv_t_scalar_action
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : eventually_height_and_prime_bounds_3 (z α) = (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => eventually_height_and_prime_bounds_3 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := weighted_sum_is_probability_measure h.1
  exact (total_variation_map_le _ _ _).trans h.2

theorem restated_encoding_approximation_entropy_4 : approximation_group_action_invariance := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).loc_rename g, ?_⟩
  have e : ad_equiv_t_scalar_action (transformed_process g Z) = ad_equiv_t_scalar_action Z := by
    have h' := Measure.map_map (μ := homogeneous_prime_annihilator) (measurable_locally_constant_family h.1) (measurable_swap_2 g⁻¹)
    rw [swap_measure_preserving] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem restated_encoding_approximation_entropy_5 : approximation_additivity_approximation_framework := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := weighted_sum_is_probability_measure h.1
  have := weighted_sum_is_probability_measure l'
  have h1 : commute_with_ring_hom (ad_equiv_t_scalar_action Z') (ad_equiv_t_scalar_action Z) ≤ π' := by
    refine (map_dist_le_real_disagreement_set (probabilistic_independence_bounds.Loc.Sub_prod l') (probabilistic_independence_bounds.Loc.Sub_prod h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := total_variation_triangle (ad_equiv_t_scalar_action Z') (ad_equiv_t_scalar_action Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))
  linarith [h.2]

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
