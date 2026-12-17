module
public import Proofs.twin_prime_gap_bounds
public import Proofs.main_conjecture_consequences

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

theorem transformed_K_property {K : ℕ → ℕ} (hK : abc_approximation_property_def K) (h₁ : parity_decomposition_and_high_multiplicity)
    (h₂ : logarithmic_count_of_solutions) (h₃ : radical_properties) (h : powerful_number_bounds) :
    twin_prime_count_bound (bound_coefficient_K_j K) := by
  intro j x hx
  have hK' : abc_inequality (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem transformed_K_property_alt {K : ℕ → ℕ} (hK : abc_approximation_property_def K)
    (h : cube_power_free_base_bounds) : bounded_gaps_property (bound_K_base K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (abc_inequality_implies_generalized_linear_bound (by norm_num) h')

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
