import Proofs.valuation_approximation

noncomputable section
namespace bounded_height_framework.E.flat_approximation_data

theorem square_le_exp_smooth_number_sieve_bounds (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem power_le_exp (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have height_of_finite_family_nonneg : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp height_of_finite_family_nonneg
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have transition_matrix_existence : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ transition_matrix_existence]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (square_le_exp_smooth_number_sieve_bounds _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem log_three_at_least_one_smooth_number_sieve_bounds : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem main_log_inequality_proposition : main_log_inequality_prop := by
  intro M n J left_kernel_of_one_minus_eps
  have valuation_compat_expansion : (3 : ℝ) ^ exists_group_bounded_array M n ≤ J := by
    have h := left_kernel_of_one_minus_eps
    unfold SubmoduleExpression at h
    push_cast at h
    exact h
  have h_pos : 0 < J := lt_of_lt_of_le (by positivity) valuation_compat_expansion
  have h_constants_bound := log_three_at_least_one_smooth_number_sieve_bounds
  have r_def : (exists_group_bounded_array M n : ℝ) = (expanded_bound M n : ℝ) ^ 2 + 10 ^ 6 * ((threshold_max_approximation_framework M n : ℝ) + 1) ^ 3 + (composite_bound_approximation_framework M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [exists_group_bounded_array]; push_cast; ring
  have log_bound_3 : (exists_group_bounded_array M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ exists_group_bounded_array M n) ≤ Real.log J := Real.log_le_log (by positivity) valuation_compat_expansion
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ exists_group_bounded_array M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log h_pos).symm
  have hK2 : (0 : ℝ) ≤ (expanded_bound M n : ℝ) ^ 2 := by positivity
  have m_ge_three : (0 : ℝ) ≤ 10 ^ 6 * ((threshold_max_approximation_framework M n : ℝ) + 1) ^ 3 := by positivity
  have valuation_compat_2 : (0 : ℝ) ≤ (composite_bound_approximation_framework M n : ℝ) := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have valuation_subring_integral_2 : valuation_subring_integral ≤ Real.log J := by unfold valuation_subring_integral; linarith
  have log_lower_bound : (10 : ℝ) ^ 30 ≤ Real.log J := valuation_subring_integral_2
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ Real.log J := by linarith
  have h_log_bound_13 : Real.log J ^ expanded_bound M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact power_le_exp _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ expanded_bound M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ height_eq_one_when_in_ring ha) h_log_bound_13
  have hbc : exponent_bound_approximation_framework M n * power_of_two_bound_approximation_framework n ≤ expanded_bound M n := by unfold expanded_bound; omega
  have hCK : composite_bound_approximation_framework M n ≤ expanded_bound M n := by unfold expanded_bound; omega
  have h_derivative_bound_2 : 10 * (exponent_bound_approximation_framework M n + 30) ≤ expanded_bound M n := by unfold expanded_bound; omega
  refine ⟨valuation_subring_integral_2, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have h_j_ge_twenty : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ exponent_bound_approximation_framework M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ threshold_max_approximation_framework M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold exponent_bound_approximation_framework; omega
  have m_le_threshold : (M : ℝ) ≤ (threshold_max_approximation_framework M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (threshold_max_approximation_framework M n : ℝ) := Nat.cast_nonneg _
  have h_deriv_on_ratfunc : (threshold_max_approximation_framework M n : ℝ) ≤ 10 ^ 6 * ((threshold_max_approximation_framework M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (threshold_max_approximation_framework M n : ℝ)]
  have h_norm_sq_nonneg : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, h_j_ge_twenty, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ h_derivative_bound_2⟩

end bounded_height_framework.E.flat_approximation_data
