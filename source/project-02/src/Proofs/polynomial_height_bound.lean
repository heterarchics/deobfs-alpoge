module
public import Proofs.weighted_homogeneous_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data

open diophantine_approximation_height_bounds bounded_height_framework.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height MvPolynomial

def mv_polynomial_weight_subadditive : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q

def coefficient_nat_abs_sum_bounds : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q

def height_homogeneous_component_le : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), sum_abs_coeffs_bounded_complexity_framework (homogeneousComponent n P) ≤ sum_abs_coeffs_bounded_complexity_framework P

def height_bind_one_bound : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, sum_abs_coeffs_bounded_complexity_framework (f v) ≤ L) → sum_abs_coeffs_bounded_complexity_framework (bind₁ f G) ≤ sum_abs_coeffs_bounded_complexity_framework G * L ^ G.totalDegree

def height_bind_from_mul : Prop := mv_polynomial_weight_subadditive → coefficient_nat_abs_sum_bounds → height_bind_one_bound

def toroidal_norm_invariance : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (g i) (f i)) →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def prod_predicate_from_mul : Prop := coefficient_nat_abs_sum_bounds → toroidal_norm_invariance

def aeval_norm_bound_polynomial_height_multiplicativity : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ sum_abs_coeffs_bounded_complexity_framework P * R ^ P.totalDegree

def coeff_bound_from_roots_of_unity : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def height_bound_from_coeff_bound : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (sum_abs_coeffs_bounded_complexity_framework P : ℝ) ≤ (M : ℝ) ^ n * V

def affine_linear_polynomial : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data
