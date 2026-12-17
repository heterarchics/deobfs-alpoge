module
public import Proofs.abelian_height_morphism
public import Proofs.adelic_height_formula
public import Proofs.twisted_polynomial_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def normalized_theta_ratio_gaussian_theta_transformations {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M)
    (z : Fin g → ℂ) : ℂ :=
  theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM)

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F]

def abelian_period_matrix_condition (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  holomorphic_frame_condition t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def scaled_period_map (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.morphism_group σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def function_field_local_representability (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.morphism_group σ)
    (f : A.functionField_abelian_scheme_morphisms) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = evaluate_section (Additive.toMul (ψ z)).left U s

end geometrically_integral_proper_over_spec

def global_analytic_independence_property_gaussian_theta_transformations_2 : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    (∀ (f : A.functionField_abelian_scheme_morphisms) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.function_field_local_representability (A.scaled_period_map u N M) f h V) ∧
    (∀ (f f' : A.functionField_abelian_scheme_morphisms) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.function_field_local_representability (A.scaled_period_map u N M) f h V → A.function_field_local_representability (A.scaled_period_map u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField_abelian_scheme_morphisms) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def theta_ratio_linear_combination_property : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω → A.abelian_period_matrix_condition t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : derivation_rank_kernel_structure A.dim M → L), i.comp (algebraMap K L) = σ →
      proportional_to_embedding i (theta_series_zero_linear_term M Ω) y → A.galois_triviality_extends_to_L (4 * M ^ 2) j →
    ∀ c : derivation_rank_kernel_structure A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField_abelian_scheme_morphisms),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, normalized_theta_ratio_gaussian_theta_transformations hM Ω c z = ∑ k, i (a k) * h k z

def homogeneous_rational_function_property_gaussian_theta_transformations_2 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.morphism_group σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω →
      A.abelian_period_matrix_condition t u N Ω →
    ∀ (f : A.functionField_abelian_scheme_morphisms) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (derivation_rank_kernel_structure A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.function_field_local_representability (A.scaled_period_map u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) P / eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q

def main_implication_chain_one_gaussian_theta_transformations : Prop :=
  differentiability_of_periodic_function → ideal_is_prime_gaussian_theta_transformations_4 → zero_monomial_not_in_ideal_gaussian_theta_transformations_4 → global_analytic_independence_property_gaussian_theta_transformations_2 →
    theta_ratio_linear_combination_property → homogeneous_rational_function_property_gaussian_theta_transformations_2 → integrality_range_property →
    main_conclusion_statement_gaussian_theta_transformations

def algebraic_independence_transfer_gaussian_theta_transformations_2 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω → A.abelian_period_matrix_condition t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : derivation_rank_kernel_structure A.dim M → L), i.comp (algebraMap K L) = σ →
      proportional_to_embedding i (theta_series_zero_linear_term M Ω) y → A.galois_triviality_extends_to_L (4 * M ^ 2) j →
      ideal_base_change_property L i Ω M

def main_implication_chain_two_gaussian_theta_transformations_3 : Prop :=
  differentiability_of_periodic_function → homogeneous_component_in_ideal_gaussian_theta_transformations_2 → global_analytic_independence_property_gaussian_theta_transformations_2 → theta_ratio_linear_combination_property →
    integrality_range_property → algebraic_independence_transfer_gaussian_theta_transformations_2

end bounded_height_framework.gaussian_theta_transformations
