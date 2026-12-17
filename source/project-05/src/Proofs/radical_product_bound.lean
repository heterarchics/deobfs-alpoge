module
public import Proofs.root_separation_bound
public import Proofs.product_factorial_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density bounded_height_framework.squarefree_gap_density.conjecture_chain_to

namespace product_bound_from_root_bound

theorem arithmetic_identity (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem euler_phi_positive_via_radical (m : ℕ) : 0 < radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end product_bound_from_root_bound

open product_bound_from_root_bound in
theorem main_theorem_product_bound_from_root_bound : product_bound_from_root_bound := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have delta_bound_hypothesis : x ≤ C * (radical_diophantine_approximation_height_bounds P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [arithmetic_identity] at this
  have r_nonneg : (0 : ℝ) < radical_diophantine_approximation_height_bounds P := by exact_mod_cast euler_phi_positive_via_radical P
  have log_bound_2 : ((∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m : ℕ) : ℝ) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast product_factorial_inequality hB hR n k
  have h_subset_span : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast consecutive_product_upper_bound n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h_subset_span 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← power_identity_product_factorial_bounds (n : ℝ) quadratic_form_real_part_nonnegativity k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (radical_diophantine_approximation_height_bounds P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 delta_bound_hypothesis 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m : ℕ) : ℝ) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 ≤
      ((quadratic_coefficient_bound_equal_sums_powers_main c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 := by
    refine log_bound_2.trans (hP2.trans ?_)
    have : ((quadratic_coefficient_bound_equal_sums_powers_main c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [quadratic_coefficient_bound_equal_sums_powers_main, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (radical_diophantine_approximation_height_bounds P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos r_nonneg 2)
  simpa using this

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
