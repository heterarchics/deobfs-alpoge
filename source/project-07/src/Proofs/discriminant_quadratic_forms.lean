module
public import Proofs.polynomial_bounded_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework.quadratic_form_reduction

open Polynomial Real

def discriminant_product_formula_quadratic_form_reduction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → splits_into_linear_factors p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def homogenization_existence : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ substitute_linear_form γ n p = q.homogenize n

def homogenized_coeff_bound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → splits_into_linear_factors p α → q.natDegree ≤ n → substitute_linear_form γ n p = q.homogenize n →
      (max_coeff_nat_abs q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def binary_quadratic_form_reduction : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def quadratic_form_definition : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    weighted_quadratic_form α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def quadratic_form_positive_quadratic_form_reduction : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < weighted_variance_numerator α c

def column_ratio_bound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → splits_into_linear_factors p α → (∀ i, 0 < c i) → IsUnit γ.det →
      weighted_quadratic_form α c (γ 0 0) (γ 1 0) ≤ weighted_quadratic_form α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * weighted_quadratic_form α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          weighted_quadratic_form α c (γ 0 1) (γ 1 1)

def product_norm_amgm_bound : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (weighted_quadratic_form α c u₀ u₁ + weighted_quadratic_form α c w₀ w₁) / n) ^ n

def auxiliary_polynomial_existence_quadratic_form_reduction : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    splits_into_linear_factors p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ equivalent_under_unimodular n p q ∧
        (max_coeff_nat_abs q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * discriminant_ratio_quadratic_form_reduction α c) ^ (1 / ((n : ℝ) - 2))

def main_theorem_implication_chain_quadratic_form_reduction : Prop :=
  discriminant_product_formula_quadratic_form_reduction → homogenization_existence → homogenized_coeff_bound → binary_quadratic_form_reduction → quadratic_form_definition →
    quadratic_form_positive_quadratic_form_reduction → column_ratio_bound → product_norm_amgm_bound → auxiliary_polynomial_existence_quadratic_form_reduction

end bounded_height_framework.quadratic_form_reduction
