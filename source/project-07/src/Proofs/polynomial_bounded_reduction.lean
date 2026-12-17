module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework.quadratic_form_reduction

open Polynomial Real Module

def max_coeff_nat_abs (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def substitute_linear_form (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def equivalent_under_unimodular (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ substitute_linear_form γ n p = q.homogenize n

def bounded_reduction_property_quadratic_form_reduction (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ equivalent_under_unimodular n p q ∧ (max_coeff_nat_abs q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def bounded_reduction_exists : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, bounded_reduction_property_quadratic_form_reduction n C e

def computable_bounded_reduction : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → bounded_reduction_property_quadratic_form_reduction n (C n) (e n)

def splits_into_linear_factors {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def cross_ratio_ratio {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def discriminant_bound_number_field_2 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → splits_into_linear_factors p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def weighted_quadratic_form {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def weighted_variance_numerator {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def prime_pow_log_weight {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def discriminant_ratio_quadratic_form_reduction {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  weighted_variance_numerator α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, prime_pow_log_weight α c i j

def height_bound_quadratic_form_reduction (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def auxiliary_exponent_bound_quadratic_form_reduction (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def exponential_growth_bound_quadratic_form_reduction (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end bounded_height_framework.quadratic_form_reduction
