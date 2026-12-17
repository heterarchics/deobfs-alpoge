module
public import Proofs.pairwise_sum_squares_bound
public import Proofs.algebraic_height_squares
public import Proofs.vanishing_conjecture_implications

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open Polynomial diophantine_approximation_height_bounds

def subset_sum_nonsquare_conjecture : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def polynomial_eval_nonsquare_conjecture : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def unit_value_vanishing_without_gcd : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → nonzero_gradient_condition F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def conjecture_implies_subset_sum : Prop := bounded_squares_product_roots → subset_sum_nonsquare_conjecture

def conjecture_implies_eval_nonsquare : Prop := valuation_height_bounds_4.sublinear_error_vojta_conjecture → polynomial_eval_nonsquare_conjecture

def conjecture_implies_unit_value_no_gcd : Prop := uniform_linear_growth_bound → unit_value_vanishing_without_gcd

end valuation_height_bounds_4.diophantine_square_bounded_propositions
