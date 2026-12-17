module
public import Proofs.gaussian_theta_transformations_11

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial

def smooth_local_parametrization : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ), P.IsPrime →
    (∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 →
      ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → ι → ℂ) (w₀ : Fin d → ℂ),
        IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
        Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ P ∧
        ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ P ∩ O ⊆ Φ '' V) →
    Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk P h))

def uniform_smooth_parametrization : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    haveI : NeZero M := ⟨hM.ne'⟩
    ∀ s, mod2_compatibility s → ∀ x ∈ zeroLocus ℂ (theta_ideal g M),
      eval x (theta_product_polynomial M s) ≠ 0 →
        ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → derivation_rank_kernel_structure g M → ℂ)
          (w₀ : Fin d → ℂ), IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
          Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ (theta_ideal g M) ∧
          ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ (theta_ideal g M) ∩ O ⊆ Φ '' V

def lift_mod4_nonvanishing : Prop :=
  ∀ (g M : ℕ) [NeZero M], 4 ∣ M → ∀ v : (Fin g → Fin 2) × (Fin g → Fin 2),
    ∃ u : (Fin g → Fin 4) × (Fin g → Fin 4), (∀ j, (u.1 j : ℕ) % 2 = v.1 j ∧
      (u.2 j : ℕ) % 2 = v.2 j) ∧ X (lift_fin4_to_finM M u) ∉ theta_ideal g M

end bounded_height_framework_2.gaussian_theta_transformations
