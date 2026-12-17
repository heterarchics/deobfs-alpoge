module
public import Mathlib

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

def bounded_squares_product_roots : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def bounded_pairwise_square_sum : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def cross_pair_sum_squares_bounded : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def pairwise_sum_squares_bounded : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def subset_sum_non_square_bound : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def consecutive_product_solutions_bounded : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def bounded_squares_implies_bounded_pairwise_sum : Prop := bounded_squares_product_roots → bounded_pairwise_square_sum

def implies_cross_pair_bounded : Prop := bounded_squares_product_roots → cross_pair_sum_squares_bounded

def implies_pairwise_bounded : Prop := bounded_squares_product_roots → pairwise_sum_squares_bounded

def implies_subset_sum_non_square : Prop := bounded_squares_product_roots → subset_sum_non_square_bound

def implies_consecutive_product_bounded : Prop := bounded_squares_product_roots → consecutive_product_solutions_bounded

def cross_implies_pairwise_bounded : Prop := cross_pair_sum_squares_bounded → pairwise_sum_squares_bounded

def cross_implies_subset_sum_non_square : Prop := cross_pair_sum_squares_bounded → subset_sum_non_square_bound

end valuation_height_bounds_4.diophantine_square_bounded_propositions
