module

public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private lemma scalar_mul_preserves_property_gaussian_theta_transformations_2 {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complex_differentiability_on_positive_definite F) : complex_differentiability_on_positive_definite (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma unitary_of_special {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    τ ∈ positive_definite_imaginary_set g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma measurable_and_continuous_on_function (hG : frame_function_analyticity) {g M : ℕ}
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ)
    (s : derivation_rank_kernel_structure g M ⊕ Frame g M) :
    complex_differentiability_on_positive_definite (fun τ => theta_transformed σ ζ τ s) ∧
      ContinuousOn (fun τ => theta_transformed σ ζ τ s) (positive_definite_imaginary_set g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨scalar_mul_preserves_property_gaussian_theta_transformations_2 (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨scalar_mul_preserves_property_gaussian_theta_transformations_2 (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem conjunction_of_two_props_main_result : frame_analyticity_and_continuity_implies_continuity_conjecture := by
  intro hG hP g M σ ζ G
  have h := (hP g (derivation_rank_kernel_structure g M ⊕ Frame g M) (fun s τ => theta_transformed σ ζ τ s)
    (measurable_and_continuous_on_function hG σ ζ) G).2
  exact h.mono fun τ hτ => unitary_of_special hτ

end bounded_height_framework_2.gaussian_theta_transformations
