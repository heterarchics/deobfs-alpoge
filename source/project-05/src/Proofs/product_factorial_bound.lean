module
public import Proofs.squarefree_gap_density_6

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace conjecture_chain_to

theorem product_factorial_inequality (hB : high_multiplicity_part) (hR : fibonacci_basic_properties) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m) * radical_diophantine_approximation_height_bounds (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m) *
      (∏ m ∈ Finset.Ioc n (n + k), radical_diophantine_approximation_height_bounds m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem consecutive_product_upper_bound (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem power_identity_product_factorial_bounds (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end conjecture_chain_to

open conjecture_chain_to in
theorem conjecture_chain_assembly : conjecture_chain_to := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, derivation_valuation_transfer_from_hypotheses⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have delta_bound_hypothesis := derivation_valuation_transfer_from_hypotheses n hn
  have r_nonneg : (0 : ℝ) < radical_diophantine_approximation_height_bounds P := lt_of_lt_of_le (by positivity) delta_bound_hypothesis
  have log_bound_2 : ((∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m : ℕ) : ℝ) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast product_factorial_inequality hB hR n k
  have h_subset_span : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast consecutive_product_upper_bound n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h_subset_span 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← power_identity_product_factorial_bounds (n : ℝ) quadratic_form_real_part_nonnegativity k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) delta_bound_hypothesis 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), high_multiplicity_part_2 m : ℕ) : ℝ) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (radical_diophantine_approximation_height_bounds P : ℝ) ^ 2 :=
    log_bound_2.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos r_nonneg 2)
  simpa using this

end bounded_height_framework.squarefree_gap_density
