module
public import Proofs.theta_ratio_transcendence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry MvPolynomial

def dense_preimage_property : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens), Nonempty W → ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ z ∈ V₀, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W

def local_approximation_property_gaussian_theta_transformations : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField_abelian_scheme_morphisms) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.function_field_local_representability (A.scaled_period_map u N M) f h V

def density_implies_approximation_gaussian_theta_transformations_2 : Prop := dense_preimage_property → local_approximation_property_gaussian_theta_transformations

def uniqueness_of_approximation_gaussian_theta_transformations : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (f f' : A.functionField_abelian_scheme_morphisms) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.function_field_local_representability (A.scaled_period_map u N M) f h V → A.function_field_local_representability (A.scaled_period_map u N M) f' h V →
      f = f'

def density_implies_uniqueness : Prop := dense_preimage_property → uniqueness_of_approximation_gaussian_theta_transformations

def linear_independence_vanishing_gaussian_theta_transformations : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField_abelian_scheme_morphisms) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def function_independence_vanishing : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField_abelian_scheme_morphisms) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty → LinearIndependent F f →
      (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, c k = 0

def function_independence_implies_coefficient_independence_gaussian_theta_transformations_2 : Prop :=
  function_independence_vanishing → linear_independence_vanishing_gaussian_theta_transformations

def periodic_functional_equation_implies_rational_ratio : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)) * H z =
        G z * H (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ))) →
    ∃ (P Q : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) (e : ℕ), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
      (∃ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q ≠ 0) ∧
      ∀ z, G z * eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q = H z * eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) P

def local_rational_approximation_on_abelian_variety : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField_abelian_scheme_morphisms) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (G H h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧
        Differentiable ℂ G ∧ Differentiable ℂ H ∧ IsOpen V ∧ V.Nonempty ∧
        A.function_field_local_representability (A.scaled_period_map u N M) f h V ∧ (∀ z ∈ V, H z ≠ 0 ∧ h z = G z / H z) ∧
        ∀ v, u (N.mulVec v) = 0 → ∀ z, G (z + (M : ℂ) • v) * H z = G z * H (z + (M : ℂ) • v)

def global_rational_representation_on_abelian_scheme : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ f : A.functionField_abelian_scheme_morphisms, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W))
      (G H : (Fin A.dim → ℂ) → ℂ),
      (A.toOver.left.germToFunctionField W).hom s = f ∧ Differentiable ℂ G ∧ Differentiable ℂ H ∧
      (∃ z, H z ≠ 0) ∧
      ∀ z, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W →
        H z * geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W s = G z

def main_implication_chain_gaussian_theta_transformations_8 : Prop :=
  dense_preimage_property → global_rational_representation_on_abelian_scheme → local_rational_approximation_on_abelian_variety

def extended_implication_chain_gaussian_theta_transformations : Prop :=
  differentiability_of_periodic_function → periodic_functional_equation_implies_rational_ratio → local_rational_approximation_on_abelian_variety →
    homogeneous_rational_function_property_gaussian_theta_transformations_2

end bounded_height_framework.gaussian_theta_transformations
