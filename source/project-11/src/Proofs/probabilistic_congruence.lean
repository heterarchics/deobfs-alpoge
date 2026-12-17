import Proofs.gaussian_measure_approximation_2
import Proofs.local_approximation
import Proofs.pi_measure_box_reindex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def probabilistic_invariance_under_embedding : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → ∀ e : τ ↪ σ, gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Z ∘ e) (z ∘ e) π

def probabilistic_marginal_property : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → ∀ α, locally_approximable_within_error (Z α) (z α) π

def probabilistic_invariance_under_group_action : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → ∀ g : exists_renaming_subgroup, gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (apply_function_to_family g Z) z π

def probabilistic_additivity_of_threshold : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index)
  (z : σ → ℝ) (π π' : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → (∀ α, Loc (Z' α)) → disagreement_probability_le Z Z' π' →
  gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z' z (π + π')

def approx_congruence_composition : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → integer_field_index) (π : ℝ),
  disagreement_probability_le Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  disagreement_probability_le (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def exp_bound_implies_measure_bound : Prop := ∀ (X : integer_field_index) (x π : ℝ), locally_approximable_within_error X x π →
  probability_x (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def approx_congruence_symmetric : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index) (π : ℝ),
  disagreement_probability_le Z Z' π → disagreement_probability_le Z' Z π

def approx_congruence_transitive : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → integer_field_index) (π π' : ℝ),
  disagreement_probability_le Z Z' π → disagreement_probability_le Z' Z'' π' → disagreement_probability_le Z Z'' (π + π')

def modular_approx_monotone : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p p' : ℝ), approximation_by_modular_encoding q Z E p → p ≤ p' → approximation_by_modular_encoding q Z E p'

def approx_congruence_g_action : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index) (π : ℝ)
  (g : exists_renaming_subgroup), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → disagreement_probability_le Z Z' π →
  disagreement_probability_le (apply_function_to_family g Z) (apply_function_to_family g Z') π

def g_action_composition : Prop := ∀ {σ : Type} (g g' : exists_renaming_subgroup) (Z : σ → integer_field_index),
  apply_function_to_family (g * g') Z = apply_function_to_family g (apply_function_to_family g' Z)

def approximation_monotone_multivariate_polynomial_homogeneous : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_field_index) (z : σ → ℝ)
  (π π' : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → π ≤ π' → gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π'

private theorem process_is_probability_measure {σ : Type} [Finite σ] {Z : σ → integer_field_index}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (gaussian_measure_on_integer_field Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_locally_constant_family l).aemeasurable).2 inferInstance

private def group_to_measurable_equiv (g : exists_renaming_subgroup) : product_finite_type ≃ᵐ product_finite_type where
  toEquiv := g.1.symm
  measurable_toFun := measurable_swap_2 g⁻¹
  measurable_invFun := measurable_swap_2 g

theorem probabilistic_invariance_under_embedding_main : probabilistic_invariance_under_embedding := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := process_is_probability_measure h.1
  have h1 : gaussian_measure_on_integer_field (Z ∘ e) = (gaussian_measure_on_integer_field Z).map fun x b => x (e b) := by
    rw [gaussian_measure_on_integer_field, gaussian_measure_on_integer_field, Measure.map_map Measurable.of_discrete (measurable_locally_constant_family h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => eventually_height_and_prime_bounds_3 ((z ∘ e) b)) = _ from
    (pi_measure_map_embedding_pi_measure_box_2 (fun α => eventually_height_and_prime_bounds_3 (z α)) e).symm]
  exact (total_variation_map_le _ _ _).trans h.2

theorem probabilistic_marginal_property_main : probabilistic_marginal_property := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := process_is_probability_measure h.1
  have h1 : well_typed_assignment.map (Z α) = (gaussian_measure_on_integer_field Z).map fun x => x α := by
    rw [gaussian_measure_on_integer_field, Measure.map_map Measurable.of_discrete (measurable_locally_constant_family h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => eventually_height_and_prime_bounds_3 (z α)) α).map_eq]
  exact (total_variation_map_le _ _ _).trans h.2

theorem probabilistic_invariance_under_group_action_main : probabilistic_invariance_under_group_action := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).loc_rename g, ?_⟩
  have e : gaussian_measure_on_integer_field (apply_function_to_family g Z) = gaussian_measure_on_integer_field Z := by
    have h' := Measure.map_map (μ := well_typed_assignment) (measurable_locally_constant_family h.1) (measurable_swap_2 g⁻¹)
    rw [swap_measure_preserving] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem probabilistic_additivity_of_threshold_main : probabilistic_additivity_of_threshold := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := process_is_probability_measure h.1
  have := process_is_probability_measure l'
  have h1 : total_variation_distance (gaussian_measure_on_integer_field Z') (gaussian_measure_on_integer_field Z) ≤ π' := by
    refine (map_dist_le_real_disagreement_set (probabilistic_independence_bounds.Loc.Sub_prod l') (probabilistic_independence_bounds.Loc.Sub_prod h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, total_variation_triangle (gaussian_measure_on_integer_field Z') (gaussian_measure_on_integer_field Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))]

theorem approx_congruence_composition_proof : approx_congruence_composition := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem exp_bound_measure_proof : exp_bound_implies_measure_bound := by
  intro X x π ⟨hl, ht⟩
  have key := total_variation_bounds_set_diff (well_typed_assignment.map X) (eventually_height_and_prime_bounds_3 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 hl) MeasurableSet.of_discrete,
    measureReal_def (eventually_height_and_prime_bounds_3 _), pi_measure_box.uniform_on_box_complement_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem approx_congruence_symmetric_main : approx_congruence_symmetric := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem approx_congruence_transitive_main : approx_congruence_transitive := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := well_typed_assignment) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem modular_approx_monotone_main : modular_approx_monotone := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem g_action_preserves_pi_congruence : approx_congruence_g_action := by
  intro σ _ Z Z' π g _ _ h
  have hP : well_typed_assignment.map (group_to_measurable_equiv g) = well_typed_assignment := swap_measure_preserving g⁻¹
  refine le_of_eq_of_le ?_ h
  change well_typed_assignment.real (group_to_measurable_equiv g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (group_to_measurable_equiv g).map_apply, hP]
  rfl

theorem g_action_composition_law : g_action_composition := fun _ _ _ => rfl

theorem approximation_error_monotonicity : approximation_monotone_multivariate_polynomial_homogeneous :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end multivariate_polynomial_homogeneous
