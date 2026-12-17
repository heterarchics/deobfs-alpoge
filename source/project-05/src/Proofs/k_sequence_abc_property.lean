module
public import Proofs.factorial_growth_bound_2
public import Proofs.main_conjecture_consequences

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem k_sequence_base_case {K : ℕ → ℕ} (hK : abc_approximation_property_def K) : abc_inequality 1 (K 0) := by
  simpa using hK 0

theorem k_sequence_triple_property {K : ℕ → ℕ} (hK : abc_approximation_property_def K)
    (h₁ : radical_upper_bound_by_four_to_omega) (h₂ : stirling_inequality_squarefree_gap_density_3) (h₃ : log_inequalities_2) :
    log_factorial_bound_property (bound_K0_B (K 0)) :=
  h₃ h₁ h₂ (K 0) (implies_from_valuation_height_bounds_5_4 one_pos (k_sequence_base_case hK))

theorem k_sequence_pair_property {K : ℕ → ℕ} (hK : abc_approximation_property_def K)
    (h₁ : radical_upper_bound_by_four_to_omega) (h₂ : prop_one_param_construction) :
    power_factorial_bound_property (bound_K0_a_B (K 0)) :=
  h₂ h₁ (K 0) (implies_from_valuation_height_bounds_5_3 one_pos (k_sequence_base_case hK))

theorem k_sequence_full_property {K : ℕ → ℕ} (hK : abc_approximation_property_def K)
    (h₁ : factorial_perfect_power_bound) (h₂ : product_sum_inequality) (h₃ : power_inequality_2ab_2)
    (h₄ : prop_K_convergence) (h₅ : prop_K_implies_transform) :
    factorial_factor_gap_property (sum_bound_K_m K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => abc_inequality_implies_power_plus_factorial_bound (by positivity) (hK (k - 1)))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
