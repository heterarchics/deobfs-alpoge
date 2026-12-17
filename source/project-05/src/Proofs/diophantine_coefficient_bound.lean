module
public import Proofs.prime_gap_resultant_bound
public import Proofs.binary_form_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds

def bounded_coefficient_diophantine_bound : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ partial_sum_of_derivative_norms : ℝ, 2 ≤ partial_sum_of_derivative_norms → (∀ i, |(f.coeff i : ℝ)| ≤ partial_sum_of_derivative_norms) →
      ∀ a b : ℤ, IsCoprime a b → eval_two_var_poly n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ partial_sum_of_derivative_norms ^ A * |((eval_two_var_poly n f a b : ℤ) : ℝ)|

def conditional_diophantine_bound : Prop := squarefree_value_density.squarefree_value_upper_bound_statement → bounded_coefficient_diophantine_bound

end valuation_height_bounds_4
