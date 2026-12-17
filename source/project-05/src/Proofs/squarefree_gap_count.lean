module
public import Proofs.squarefree_gap_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def squarefree_gap_construction (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, cubic_form_sq_plus_one c k ≤ x → quadratic_bound_k k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def q_bound_by_x_squared_2 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, binomial_product_bound c → divisor_count_reciprocal_sq_bounds → squarefree_factorization_2 →
    div_mod_filter_bounds → subset_product_inequality → squarefree_gap_construction c

def squarefree_count_upper_bound_equal_sums_powers_main (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, cubic_form_sq_plus_one c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (exponential_bound_k_equal_sums_powers_main k : ℝ) * x / (t : ℝ) ^ k

def exponential_bound_lower_estimates : Prop :=
  ∀ c : ℕ → ℕ → ℕ, squarefree_gap_construction c → squarefree_run_length_bound_squarefree_gap_density_2 → squarefree_shift_counting_bound →
    reciprocal_sq_tail_bound → squarefree_count_upper_bound_equal_sums_powers_main c

def squarefree_count_global_bound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | cubic_form_sq_plus_one c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (exponential_bound_k_equal_sums_powers_main k : ℝ) * N / (t : ℝ) ^ k

def local_implies_global_count : Prop := ∀ c : ℕ → ℕ → ℕ, squarefree_count_upper_bound_equal_sums_powers_main c → squarefree_count_global_bound c

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
