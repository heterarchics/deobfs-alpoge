module
public import Proofs.effective_nullstellensatz_11

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

def multivariate_division_by_delta_property : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (R : Type) [CommRing R] (X' : Finset ι) (δ : MvPolynomial ι R)
    (h : ι → MvPolynomial ι R) (s : ℕ), (∀ v ∈ δ.vars, v ∉ X') →
    (∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') → δ.totalDegree ≤ s →
    (∀ x ∈ X', (h x).totalDegree ≤ s) → ∀ q : MvPolynomial ι R,
      ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R), (∀ v ∈ q₁.vars, v ∉ X') ∧
        q₁.totalDegree ≤ q.totalDegree * (s + 1) ∧
        (∀ x, (e x).totalDegree ≤ (q.totalDegree + 1) * (s + 1)) ∧
        δ ^ q.totalDegree * q - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

def univariate_division_by_monic_property : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (R : Type) [CommRing R] (y : ι) (a R₀ : MvPolynomial ι R)
    (d s : ℕ), R₀.degreeOf y < d → (∀ v ∈ a.vars, v ≠ y) → a.totalDegree ≤ s →
    (a * X y ^ d + R₀).totalDegree ≤ s → ∀ q : MvPolynomial ι R, ∃ Q r : MvPolynomial ι R,
      a ^ (q.totalDegree + 1) * q = Q * (a * X y ^ d + R₀) + r ∧ r.degreeOf y < d ∧
      Q.totalDegree ≤ (q.totalDegree + 1) * (s + 1) ∧
      r.totalDegree ≤ (q.totalDegree + 1) * (s + 1) ∧
      (∀ v ∈ Q.vars, v ∈ q.vars ∨ v ∈ (a * X y ^ d + R₀).vars) ∧
      (∀ v ∈ r.vars, v ∈ q.vars ∨ v ∈ (a * X y ^ d + R₀).vars)

def algebraic_independence_criterion_gaussian_theta_transformations_2 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (P : V.elimination_data_elimination_data_jacobi_presentation) (K : Type) [Field K]
    (r : MvPolynomial ι K), (∀ v ∈ r.vars, v ∉ V.dependent ∨ v = P.is_scalar_tower_map) →
    r.degreeOf P.is_scalar_tower_map < P.degree → map (Int.castRingHom K) V.Δ ≠ 0 →
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x r = 0) → r = 0

def combined_polynomial_properties_implication_gaussian_theta_transformations_2 : Prop :=
  multivariate_division_by_delta_property → univariate_division_by_monic_property → algebraic_independence_criterion_gaussian_theta_transformations_2 →
    effective_nullstellensatz_gaussian_theta_transformations_4 bound_s_squared bound_8cubed

end bounded_height_framework_2.gaussian_theta_transformations
