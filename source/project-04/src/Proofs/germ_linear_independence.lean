module
public import Proofs.density_approximation_uniqueness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry

def linear_independence_via_germ_evaluation : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W →
    ∀ (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (∀ z ∈ V, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W) →
    ∀ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → Γ(A.toOver.left, W)),
      LinearIndependent F (fun k => (A.toOver.left.germToFunctionField W).hom (s k)) →
      (∀ z ∈ V, ∑ k, c k *
        geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W (s k) = 0) →
      ∀ k, c k = 0

def implies_main_result_gaussian_theta_transformations : Prop :=
  linear_independence_via_germ_evaluation → function_independence_vanishing

end bounded_height_framework.gaussian_theta_transformations
