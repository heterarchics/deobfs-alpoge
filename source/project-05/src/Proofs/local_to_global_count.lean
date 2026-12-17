module
public import Proofs.squarefree_gap_count
public import Proofs.dyadic_interval_counting

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open bounded_height_framework.squarefree_gap_density.dyadic_counting in
theorem local_implies_global_count_theorem : local_implies_global_count := by
  intro c hT k hk N t ht
  have main_approximation_existence_e7_padic_matrix_and_dense_action : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (exponential_bound_k_equal_sums_powers_main k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) main_approximation_existence_e7_padic_matrix_and_dense_action.le
  have hstart : 1 ≤ cubic_form_sq_plus_one c k := by simp [cubic_form_sq_plus_one]
  have key := dyadic_interval_count_bound
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((exponential_bound_k_equal_sums_powers_main k : ℝ) / (t : ℝ) ^ k) hB (cubic_form_sq_plus_one c k) hstart (fun x hx => by
      calc _ ≤ (exponential_bound_k_equal_sums_powers_main k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (exponential_bound_k_equal_sums_powers_main k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((exponential_bound_k_equal_sums_powers_main k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (exponential_bound_k_equal_sums_powers_main k : ℝ) * N / (t : ℝ) ^ k := by ring

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
