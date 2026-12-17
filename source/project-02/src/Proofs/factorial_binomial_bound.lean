import Mathlib

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.factorial_binomial_inequality

theorem factorial_binomial_inequality_bound {n : ℕ} {a d K : ℝ}
    (h : ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * d -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * a) :
    d / 2 ≤ a := by
  have hinv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ M : ℕ in atTop, n ≤ M ∧ 1 ≤ M :=
    eventually_atTop.2 ⟨max n 1, fun M hM => ⟨le_of_max_le_left hM, le_of_max_le_right hM⟩⟩
  have bound_monotone_exponent : Tendsto (fun M : ℕ => (((M : ℝ) + 1) / M) ^ n) atTop (𝓝 1) := by
    have h_linear_map_2 : Tendsto (fun M : ℕ => 1 + 1 / (M : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have house_pow_le_pow_house := h_linear_map_2.pow n
    rw [one_pow] at house_pow_le_pow_house
    refine house_pow_le_pow_house.congr' ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with M hM
    have omega1_relation : (M : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
      positivity
    congr 1
    field_simp
  have ideal_restriction_norm_bound : Tendsto (fun M : ℕ => (1 + (1 - (n : ℝ)) * (1 / (M : ℝ))) ^ n) atTop (𝓝 1) := by
    have h_linear_map_2 : Tendsto (fun M : ℕ => 1 + (1 - (n : ℝ)) * (1 / (M : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (1 - (n : ℝ)))
    simpa using h_linear_map_2.pow n
  have h_sum_choose : Tendsto (fun M : ℕ => (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ideal_restriction_norm_bound tendsto_const_nhds ?_ ?_
    · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with M hM
      have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM.2
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have key := Nat.pow_le_choose (α := ℝ) n M
      have hcast : (((M + 1 - n : ℕ) : ℝ)) = (M : ℝ) + 1 - n := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast, div_le_iff₀ hfac] at key
      have hbase : 1 + (1 - (n : ℝ)) * (1 / (M : ℝ)) = ((M : ℝ) + 1 - n) / M := by
        field_simp
        ring
      rw [hbase, div_pow, le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] 
      nlinarith [pow_pos m_pos_x n]
    · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with M hM
      have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM.2
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have key := Nat.choose_le_pow_div (α := ℝ) n M
      rw [le_div_iff₀ hfac] at key
      rw [div_le_one (by positivity)]
      linarith
  have hsum : Tendsto (fun M : ℕ => (∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n)
      atTop (𝓝 0) := by
    have house_zero_eq_zero_house_function_and_theta_polynomials : Tendsto (fun M : ℕ => (n : ℝ) * (1 / (M : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul (n : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds house_zero_eq_zero_house_function_and_theta_polynomials ?_ ?_
    · filter_upwards with M
      positivity
    · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with M hM
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
      have m_pos_x : (0 : ℝ) < M := by linarith
      rw [div_le_iff₀ (by positivity)]
      have log_height_bound : ∀ j ∈ Finset.range n, (M.choose j : ℝ) ≤ (M : ℝ) ^ n / M := by
        intro j hj
        have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
        have h1 : (M.choose j : ℝ) ≤ (M : ℝ) ^ j := by
          have := Nat.choose_le_pow_div (α := ℝ) j M
          have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
          calc (M.choose j : ℝ) ≤ (M : ℝ) ^ j / j.factorial := by exact_mod_cast this
            _ ≤ (M : ℝ) ^ j := div_le_self (by positivity) hfac
        have h2 : (M : ℝ) ^ j * M ≤ (M : ℝ) ^ n := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hM1 hj'
        rw [le_div_iff₀ m_pos_x]
        nlinarith
      calc ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ∑ _j ∈ Finset.range n, (M : ℝ) ^ n / M :=
            Finset.sum_le_sum log_height_bound
        _ = (n : ℝ) * (1 / (M : ℝ)) * (M : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hlim : Tendsto (fun M : ℕ => (((M : ℝ) + 1) / M) ^ n * a -
      (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
      K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n)) atTop (𝓝 (a - d / 2)) := by
    have := ((bound_monotone_exponent.mul_const a).sub (h_sum_choose.mul_const (d / 2))).add (hsum.const_mul K)
    simpa using this
  have house_nonneg_house_function_and_theta_polynomials : ∀ᶠ M : ℕ in atTop, 0 ≤ (((M : ℝ) + 1) / M) ^ n * a -
      (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
      K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n) := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with M hM
    have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM.2
    have h_power_ineq_2 : (0 : ℝ) < (M : ℝ) ^ n := by positivity
    have hM := h M hM.1
    have heq : (((M : ℝ) + 1) / M) ^ n * a -
        (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
        K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n) =
        (((M : ℝ) + 1) ^ n * a - ((n.factorial : ℝ) / 2 * M.choose n * d -
          K * ∑ j ∈ Finset.range n, (M.choose j : ℝ))) / (M : ℝ) ^ n := by
      rw [div_pow]
      field_simp
      ring
    rw [heq]
    exact div_nonneg (by linarith) h_power_ineq_2.le
  have := ge_of_tendsto hlim house_nonneg_house_function_and_theta_polynomials
  linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.factorial_binomial_inequality
