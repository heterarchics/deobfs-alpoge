module
public import Proofs.scheme_transcendence_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Filter Topology

def differentiable_implies_strict_fderiv_gaussian_theta_transformations_3 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_2 : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W s) z₀ v ≠ 0

def main_implication_chain_gaussian_theta_transformations_11 : Prop :=
  differentiable_implies_strict_fderiv_gaussian_theta_transformations_3 → nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_2 → local_analytic_trivialization

end bounded_height_framework.gaussian_theta_transformations
