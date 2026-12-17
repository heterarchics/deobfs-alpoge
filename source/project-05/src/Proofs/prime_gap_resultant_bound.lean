module
public import Proofs.squarefree_value_density_5
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds

def no_three_consecutive_primes_in_short_interval : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (squarefree_2 (m₁ : ℤ) ∧ squarefree_2 (m₂ : ℤ) ∧ squarefree_2 (m₃ : ℤ))

def coprime_resultant_lower_bound : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ partial_sum_of_derivative_norms : ℝ, 2 ≤ partial_sum_of_derivative_norms → (∀ i, |(f.coeff i : ℝ)| ≤ partial_sum_of_derivative_norms) → ∀ a b : ℤ, IsCoprime a b →
      homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ partial_sum_of_derivative_norms ^ A * |(homogenized_polynomial_value f a b : ℝ)|

def conj_hypothesis_implies_no_three_primes : Prop := squarefree_value_density.squarefree_value_upper_bound_statement → no_three_consecutive_primes_in_short_interval

def conj_hypothesis_implies_resultant_bound : Prop := squarefree_value_density.squarefree_value_upper_bound_statement → coprime_resultant_lower_bound

end valuation_height_bounds_4
