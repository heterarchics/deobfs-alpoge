import Proofs.scaled_lattice_theta_pairing
import Proofs.gaussian_theta_summability_4

namespace bounded_height_framework.gaussian_theta_transformations.Dual

open matrix_quadratic_forms Matrix

namespace theta_analytic_properties

variable {g : ℕ}

private def dual_split_map (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : ring_automorphism_lifting.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem dual_conjugate_commutes (τ : Matrix (Fin g) (Fin g) ℂ) : affine_transform τ = ring_automorphism_lifting.K.affine_transform τ ∘ dual_split_map g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (ring_automorphism_lifting.K.embed_real_to_complex_complex_exponential_fundamentals fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [ring_automorphism_lifting.K.embed_real_to_complex_complex_exponential_fundamentals]
  simp [Function.comp_def, ring_automorphism_lifting.K.affine_transform, dual_split_map, hc, affine_transform, fromCols_mulVec]

private theorem dual_split_injective : Function.Injective (dual_split_map g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem dual_split_dense_range : DenseRange (dual_split_map g) := by
  have e : dual_split_map g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end theta_analytic_properties

open theta_analytic_properties in
theorem dual_space_main_result : dual_prop_theta_analytic_properties := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : ring_automorphism_lifting.K.symmetric_positive_definite_imaginary τ := hτ.1
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  have hper : affine_transform τ = P ∘ dual_split_map g := by rw [dual_conjugate_commutes, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (scaled_lattice_membership_dual_split_lattice _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨differentiability_of_complex_matrix_function s c, nonvanishing_of_period_matrix_gaussian_theta_transformations_3 g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap dual_algebraic_closure_Q ℂ) = algebraMap dual_algebraic_closure_Q ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.shift_flow_instance (y := fun i => σ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap dual_algebraic_closure_Q ℂ) (theta_series_with_shift_gaussian_theta_transformations_3 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp dual_split_dense_range P.continuous
  · rw [hper]
    exact P.injective.comp dual_split_injective

end bounded_height_framework.gaussian_theta_transformations.Dual
