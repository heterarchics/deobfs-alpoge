module
public import Proofs.squarefree_gap_count
public import Proofs.squarefree_run_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open squarefree_run_set

namespace exponential_bound_lower_estimates

theorem one_le_exponential_bound_lower_estimates (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ cubic_form_sq_plus_one c k := by
  unfold cubic_form_sq_plus_one
  omega

theorem ten_le (k : ℕ) : 10 ≤ quadratic_bound_k k := by
  unfold quadratic_bound_k
  omega

theorem five_times_product_le (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (exponential_bound_k_equal_sums_powers_main k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (quadratic_bound_k k : ℝ) ^ k := by positivity
  unfold exponential_bound_k_equal_sums_powers_main
  push_cast
  rw [h]
  linarith

theorem two_times_power_le (k : ℕ) : 2 * (quadratic_bound_k k : ℝ) ^ k ≤ (exponential_bound_k_equal_sums_powers_main k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold exponential_bound_k_equal_sums_powers_main
  push_cast
  linarith

end exponential_bound_lower_estimates

open exponential_bound_lower_estimates in
theorem main_result_96 : exponential_bound_lower_estimates := by
  intro c hB h_extra_60 h_intro_35 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (one_le_exponential_bound_lower_estimates c k).trans hx
  rw [ncard_equals_filter_card]
  have h_t_pos : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have abs_log_height_nonneg : (0 : ℝ) ≤ x := by positivity
  by_cases h_norm_sq_nonneg : quadratic_bound_k k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          squarefree_run_set_card_upper_bound h_extra_60 h_intro_35 hInv k (cubic_form_sq_plus_one c k) (quadratic_bound_k k) (hB k hk) x t hx hx1
            h_norm_sq_nonneg ((ten_le k).trans h_norm_sq_nonneg)
      _ ≤ _ := by gcongr; exact five_times_product_le k
  · have hc : ((squarefree_run_set_2 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast squarefree_run_set_card_bound x t hx1
    have main_approximation_existence_e7_padic_matrix_and_dense_action : (t : ℝ) ^ k ≤ (quadratic_bound_k k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ quadratic_bound_k k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (quadratic_bound_k k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ h_t_pos]
          nlinarith
      _ ≤ _ := by gcongr; exact two_times_power_le k

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
