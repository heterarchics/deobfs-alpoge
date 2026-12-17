import Proofs.approximation_framework

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

theorem measure_union_subadditivity (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  show homogeneous_prime_annihilator.real {ω | A ω ∨ B ω} ≤ homogeneous_prime_annihilator.real {ω | A ω} + homogeneous_prime_annihilator.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem encoding_additive_under_closeness_encoding_approximation_entropy : encoding_additive_under_closeness_approximation_framework := by
  intro σ _ _ q _ Z Z' E p π h morphism_evaluation_at_points
  refine ⟨h.1, ?_⟩
  refine (entropy_asymptotic_bounds.prob_mono_modular_update_probability (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α, Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((measure_union_subadditivity _ _).trans (add_le_add h.2 morphism_evaluation_at_points))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem encoding_invariant_under_renaming_encoding_approximation_entropy : encoding_invariant_under_renaming_approximation_framework := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.Loc.Sub_prod hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.loc_rename g, (probabilistic_independence_bounds.measure_invariant_under_reindexing g hA).le.trans h.2⟩

theorem encoding_preserved_under_surjective_homomorphism_encoding_approximation_entropy : encoding_preserved_under_surjective_homomorphism_approximation_framework := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs morphism_evaluation_at_points
  refine ⟨h.1.comp (probabilistic_independence_bounds.surj_hom_preserves_independence Φ hs), ?_⟩
  refine (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun kernel_nonzero => hcon ⟨α, kernel_nonzero⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (morphism_evaluation_at_points ω)) β)

theorem encoding_linear_combination_forward_encoding_approximation_entropy : encoding_linear_combination_forward_approximation_framework := by
  intro σ _ _ q _ Z E p α γ β χ h kernel_nonzero hu
  have morphism_evaluation_at_points : ∀ ω, entropy_asymptotic_bounds.eval_succ_ring_hom α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (elementary_row_equiv Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [entropy_asymptotic_bounds.eval_succ_ring_hom, elementary_row_equiv]
    · simp [entropy_asymptotic_bounds.eval_succ_ring_hom, elementary_row_equiv, Function.update_apply, hδ]
  have H := encoding_preserved_under_surjective_homomorphism_encoding_approximation_entropy q Z E p (elementary_row_equiv Z α γ β χ) _ h (entropy_asymptotic_bounds.update_hom_surjective kernel_nonzero hu _) morphism_evaluation_at_points
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => entropy_asymptotic_bounds.eval_succ_ring_hom α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [entropy_asymptotic_bounds.eval_succ_ring_hom]
    · simp [entropy_asymptotic_bounds.eval_succ_ring_hom, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem encoding_linear_combination_inverse_encoding_approximation_entropy : encoding_linear_combination_inverse_approximation_framework := by
  intro σ _ _ q _ Z E' p α γ β χ kernel_nonzero hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have b_is_unit : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have morphism_evaluation_at_points : ∀ ω, entropy_asymptotic_bounds.eval_succ_ring_hom α γ b' (-(b' * (χ : ZMod q))) (fun δ => (elementary_row_equiv Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [entropy_asymptotic_bounds.eval_succ_ring_hom, elementary_row_equiv, Function.update_apply, kernel_nonzero.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [entropy_asymptotic_bounds.eval_succ_ring_hom, elementary_row_equiv, Function.update_apply, hδ]
  refine ⟨fun δ ω => entropy_asymptotic_bounds.eval_succ_ring_hom α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    encoding_preserved_under_surjective_homomorphism_encoding_approximation_entropy q (elementary_row_equiv Z α γ β χ) E' p Z _ h (entropy_asymptotic_bounds.update_hom_surjective kernel_nonzero b_is_unit _) morphism_evaluation_at_points, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [entropy_asymptotic_bounds.eval_succ_ring_hom, Function.update_apply, kernel_nonzero.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [entropy_asymptotic_bounds.eval_succ_ring_hom, Function.update_apply, hδ]

theorem encoding_preserved_under_embedding_encoding_approximation_entropy : encoding_preserved_under_embedding_approximation_framework := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact encoding_preserved_under_surjective_homomorphism_encoding_approximation_entropy q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
