module
public import Proofs.power_divisibility_density

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial residue_field_derivations

def squarefree_values_with_non_square_products : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def polynomial_lower_bound_implies_squarefree_values : Prop := polynomial_value_lower_bound → squarefree_values_with_non_square_products

open scoped Classical in
def many_squarefree_values_positive_density : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => k_th_power_free 2 (f.eval (n : ℤ))).card

def two_hypotheses_implies_many_squarefree : Prop :=
  separable_polynomial_power_divisibility → power_divisibility_iff_no_prime_power_root_local_density_root_counting → many_squarefree_values_positive_density

def many_squarefree_implies_squarefree_values : Prop := many_squarefree_values_positive_density → squarefree_values_with_non_square_products

end valuation_height_bounds_4
