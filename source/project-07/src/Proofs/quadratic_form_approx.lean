module
public import Proofs.discriminant_quadratic_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.quadratic_form_reduction

open Polynomial Real ComplexConjugate

def distinct_roots_implies_injective : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → splits_into_linear_factors p α → Function.Injective α

def conjugate_symmetry_of_roots : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → splits_into_linear_factors p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def separation_bound_existence : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖cross_ratio_ratio (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * prime_pow_log_weight α c i j ∧ s * prime_pow_log_weight α c i j ≤ exp (2 * M)

def weighted_sum_bound_quadratic_form_reduction : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → prime_pow_log_weight α c i j ≤ E) → weighted_variance_numerator α c ≤ (n : ℝ) ^ 2 * E

def approximation_existence_quadratic_form_reduction : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    splits_into_linear_factors p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖cross_ratio_ratio (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ equivalent_under_unimodular n p q ∧ (max_coeff_nat_abs q : ℝ) ≤ height_bound_quadratic_form_reduction n M p.discr

def main_implication_chain_quadratic_form_reduction : Prop :=
  auxiliary_polynomial_existence_quadratic_form_reduction → distinct_roots_implies_injective → conjugate_symmetry_of_roots → separation_bound_existence → weighted_sum_bound_quadratic_form_reduction → quadratic_form_positive_quadratic_form_reduction →
    approximation_existence_quadratic_form_reduction

end bounded_height_framework.quadratic_form_reduction
