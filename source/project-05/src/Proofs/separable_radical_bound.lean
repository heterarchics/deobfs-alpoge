module
public import Proofs.squarefree_number_gaps
public import Proofs.vojta_height_conjectures

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def separable_poly_radical_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (product_over_prime_subset S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def radical_prime_factorization : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → radical_diophantine_approximation_height_bounds k * product_over_prime_subset S k ≤ (∏ p ∈ S with p.Prime, p) * k

def poly_eval_polynomial_growth : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def radical_bound_from_three_props : Prop := radical_prime_factorization → poly_eval_polynomial_growth → polynomial_value_lower_bound → separable_poly_radical_bound

end bounded_height_framework.squarefree_gap_density
