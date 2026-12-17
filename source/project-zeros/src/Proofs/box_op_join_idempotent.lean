module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.family_independence_lemmas
public import Proofs.admissible_density_projection
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem box_op_join_idempotent {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : product_finite_type → Box N)
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) =
      w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  classical
  have norm_sq_eq_3 : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.is_up (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have h_has_fderiv : ∀ j : h_pl_type, ¬ e.is_up (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have not_is_up : ∀ x : Pl ⊕ h_pl_type, ¬ e.is_up (pl_or_aux_to_sigma e x) := by
    rintro (π | j)
    · exact norm_sq_eq_3 π 1 (by decide)
    · exact h_has_fderiv j
  have hY : uniform_random_variable ((e.rel_update v) ∘ Z) := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp one_point_weighted_sum_probabilistic_independence_bounds (e.box_translation_preserves_uniform_fiber_cardinality v)
  have hT := ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := fun α o => (e.rel_update v) (Z o) α)).1 hY).2
  have valuation_subring_integral := additive_combinatorics_sieve.independence_of_independent_families hT
    (A := fun α o => if e.is_up α then (0 : ZMod (N α)) else (e.rel_update v) (Z o) α)
    (B := fun α o => if e.is_up α then (e.rel_update v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.is_up α
      · simp only [hα, if_true]
        exact additive_combinatorics_sieve.indep_trivial 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (additive_combinatorics_sieve.indep_trivial 0 (hT.1 α)).symm)
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (zmod_from_box_at_index e Z) (zmod_from_box_at_up e v Z) := by
    refine valuation_subring_integral.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (pl_or_aux_to_sigma e x)
      simp only [not_is_up x, if_false] at hx
      show Z o (pl_or_aux_to_sigma e x) = Z o' (pl_or_aux_to_sigma e x)
      rw [← e.box_translation_fixes_unconstrained v (Z o) _ (not_is_up x), ← e.box_translation_fixes_unconstrained v (Z o') _ (not_is_up x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.is_up (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have h_lift_preserves_pair : entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_wrt (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (zmod_from_box_at_index e Z) (zmod_from_box_at_up e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show zmod_from_box_at_index e Z o = zmod_from_box_at_index e Z o' by unfold zmod_from_box_at_index; rw [h])
      (show zmod_from_box_at_up e v Z o = zmod_from_box_at_up e v Z o' by unfold zmod_from_box_at_up; rw [h])
  have measurable_wrt_shifted_pair : entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_wrt Z (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (zmod_from_box_at_index e Z) (zmod_from_box_at_up e v Z)) := by
    intro o o' h
    have h1 : zmod_from_box_at_index e Z o = zmod_from_box_at_index e Z o' := congrArg Prod.fst h
    have h2 : zmod_from_box_at_up e v Z o = zmod_from_box_at_up e v Z o' := congrArg Prod.snd h
    apply (e.rel_update v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.box_translation_fixes_unconstrained v (Z o) _ (norm_sq_eq_3 π i hi), e.box_translation_fixes_unconstrained v (Z o') _ (norm_sq_eq_3 π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.box_translation_fixes_unconstrained v (Z o) _ (h_has_fderiv j), e.box_translation_fixes_unconstrained v (Z o') _ (h_has_fderiv j)]
      exact congrFun h1 (Sum.inr j)
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.projection_commutes_with_local_section P h_ae_linear.1, entropy_decomposition_determinant.probabilistic_independence_bounds.projection_commutes_with_local_section P h_ae_linear.2.1, entropy_decomposition_determinant.probabilistic_independence_bounds.projection_commutes_with_local_section P one_point_weighted_sum_probabilistic_independence_bounds.1,
    ← (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_map_add_and_orthogonal (W := w.A.res P) h_ae_linear).1]
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.W_eq_of_mutual_equiv h_lift_preserves_pair measurable_wrt_shifted_pair

end spectral_character_approximation.global_zeta_properties
