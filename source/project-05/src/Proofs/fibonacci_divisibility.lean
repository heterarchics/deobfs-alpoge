module
public import Proofs.fibonacci_ratio_bounds
public import Proofs.main_conjecture_consequences

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

theorem fibonacci_divisibility_result {K : ℕ → ℕ} (hK : abc_approximation_property_def K)
    (h_normalization : perfect_power_bound) (h_degree_bound : radical_lower_bound_product) (combined_height : inverse_squares_sum_bounds)
    (h_main_10 : golden_ratio_fibonacci_bounds)
    (h_denom_clearing : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_exact_fib_divisor p n →
      ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p))
    (h₁ : radical_quotient_bounds) (h₂ : counting_bound_from_chain)
    (h₃ : fibonacci_index_uniqueness) :
    log_prime_count_bound 10 (power_of_two_composite (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := implies_from_valuation_height_bounds_5_5 (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ h_normalization _ hB) h_degree_bound combined_height h_main_10) h_denom_clearing h_main_10

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
