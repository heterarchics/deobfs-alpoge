module
public import Proofs.mv_rational_function_field
public import Proofs.vojta_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open diophantine_approximation_height_bounds MvPolynomial

def unit_value_vanishing_conjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → nonzero_gradient_condition F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def nonzero_value_vanishing_conjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    nonzero_gradient_condition F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        squarefree_2 (eval x F) → eval x G = 0

def conjecture_implies_unit_value_diophantine_square_bounded_propositions_2 : Prop := uniform_linear_growth_bound → unit_value_vanishing_conjecture

def conjecture_implies_nonzero_value_diophantine_square_bounded_propositions_2 : Prop := uniform_linear_growth_bound → nonzero_value_vanishing_conjecture

def conjecture_implies_unit_value_diophantine_square_bounded_propositions_3 : Prop := lower_bound_conjecture → unit_value_vanishing_conjecture

def conjecture_implies_nonzero_value_diophantine_square_bounded_propositions_3 : Prop := lower_bound_conjecture → nonzero_value_vanishing_conjecture

end valuation_height_bounds_4.diophantine_square_bounded_propositions
