module
public import Proofs.density_approximation_uniqueness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry

def global_meromorphic_extension : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def function_field_local_meromorphic : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ f : A.functionField_abelian_scheme_morphisms, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M w)).left ⁻¹ᵁ W →
          b w * geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M w)).left W s = a w

def local_meromorphic_implies_function_field : Prop := dense_preimage_property → function_field_local_meromorphic

def final_conclusion_chain_gaussian_theta_transformations : Prop :=
  dense_preimage_property → function_field_local_meromorphic → global_meromorphic_extension →
    global_rational_representation_on_abelian_scheme

end bounded_height_framework.gaussian_theta_transformations
