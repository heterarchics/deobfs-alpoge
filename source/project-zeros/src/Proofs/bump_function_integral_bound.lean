module

public import Proofs.weighted_ratio_integral_bounds

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem bounds_and_sum_estimate {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β)
    (hβ : β ≤ 1 / 16) (hε : 0 < ε) (h_eps_lt : ε < 1 / 8) (hc1 : 0 < c1) (hΔ : 0 < Δ)
    (hu0 : 1 ≤ 2 * ε * T) (obtain_hyp : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_orthogonality_4 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_max_ideal_prop : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ ≤ T) (τ : G) :
    Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε ≤
        step_count_bound_bump_function_integral_bounds ε T Δ r ∧
      (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) ≤
        Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε + 1 ∧
      Real.exp (ε * T) ≤ step_count_bound_bump_function_integral_bounds ε T Δ r ∧ (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) ≤ Real.exp (9 / 10 * T) ∧
      Real.log (step_count_bound_bump_function_integral_bounds ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) ∧
      0 < partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) ∧
      c1 * step_count_bound_bump_function_integral_bounds ε T Δ r ≤ η * partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) ∧
      η * partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) ≤ step_count_bound_bump_function_integral_bounds ε T Δ r := by
  have valuation_subring_integral : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  set u0 := 2 * ε * T with h_u0_def
  set b := u0 / (u0 + r * Δ) with b_def_3
  set E := Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε with h_e_def_3
  have h_pos_u0 : 0 < u0 := by linarith
  have hb1 : b ≤ 1 := by rw [b_def_3, div_le_one (by positivity)]; linarith
  have eps_le_b : ε ≤ b := by
    rw [b_def_3, le_div_iff₀ (by positivity)]
    have h1 : u0 + r * Δ ≤ u0 + T := by linarith
    have h2 : ε * (u0 + T) ≤ u0 := by rw [h_u0_def]; nlinarith
    nlinarith
  have corollary_Q : 0 < b := lt_of_lt_of_le hε eps_le_b
  have fourier_parity : Real.exp (ε * T) ≤ E := by
    rw [h_e_def_3, le_div_iff₀ hε]
    have h1 : 1 ≤ Real.exp ((r : ℝ) * Δ / 2) := Real.one_le_exp (by positivity)
    have h2 : 0 < Real.exp (ε * T) := Real.exp_pos _
    have h3 : ε ≤ b * Real.exp ((r : ℝ) * Δ / 2) := by nlinarith
    calc Real.exp (ε * T) * ε ≤ Real.exp (ε * T) * (b * Real.exp ((r : ℝ) * Δ / 2)) :=
          mul_le_mul_of_nonneg_left h3 h2.le
      _ = _ := by ring
  have hEpos : 0 ≤ E := by positivity
  have hn1 : E ≤ step_count_bound_bump_function_integral_bounds ε T Δ r := by
    unfold step_count_bound_bump_function_integral_bounds
    exact Nat.le_ceil _
  have hn2 : (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) ≤ E + 1 := by
    unfold step_count_bound_bump_function_integral_bounds
    exact (Nat.ceil_lt_add_one hEpos).le
  have h_exp_bound_8 : E ≤ (1 / ε) * Real.exp ((ε + 1 / 2) * T) := by
    rw [h_e_def_3]
    have h1 : Real.exp ((r : ℝ) * Δ / 2) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (ε * T) * Real.exp (T / 2) = Real.exp ((ε + 1 / 2) * T) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) ≤ Real.exp ((ε + 1 / 2) * T) := by
      rw [← h2]
      have := Real.exp_pos (ε * T)
      have := Real.exp_pos ((r : ℝ) * Δ / 2)
      calc Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2)
          ≤ Real.exp (ε * T) * 1 * Real.exp (T / 2) := by gcongr
        _ = _ := by ring
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have bound_monotone_exponent : (1 / ε) * Real.exp ((ε + 1 / 2) * T) + 1 ≤ Real.exp (9 / 10 * T) := by
    have h1 : 1 ≤ Real.exp ((ε + 1 / 2) * T) := Real.one_le_exp (by positivity)
    have h2 : (1 / ε) * Real.exp ((ε + 1 / 2) * T) + 1 ≤ (1 / ε + 1) * Real.exp ((ε + 1 / 2) * T) := by
      nlinarith
    have h3 : 1 / ε + 1 ≤ Real.exp (11 / 40 * T) := by
      have h4 : Real.log (1 / ε + 1) ≤ 11 / 40 * T := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 / ε + 1 by
        have : 0 < 1 / ε := by positivity
        linarith)]
      calc 1 / ε + 1 = Real.exp (Real.log (1 / ε + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h4
    have h5 : Real.exp (11 / 40 * T) * Real.exp ((ε + 1 / 2) * T) ≤ Real.exp (9 / 10 * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ (1 / ε + 1) * Real.exp ((ε + 1 / 2) * T) := h2
      _ ≤ Real.exp (11 / 40 * T) * Real.exp ((ε + 1 / 2) * T) := by gcongr
      _ ≤ _ := h5
  have hnpos : (0 : ℝ) < step_count_bound_bump_function_integral_bounds ε T Δ r := lt_of_lt_of_le (Real.exp_pos _) (fourier_parity.trans hn1)
  have nonvanishing_log_representation : Real.log (step_count_bound_bump_function_integral_bounds ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) := by
    have hj_bound : 1 ≤ E := le_trans (Real.one_le_exp (by positivity)) fourier_parity
    have h1 : Real.log (step_count_bound_bump_function_integral_bounds ε T Δ r) ≤ Real.log (2 * E) :=
      Real.log_le_log hnpos (by linarith)
    have h2 : Real.log (2 * E) = Real.log 2 + ε * T + Real.log b + (r : ℝ) * Δ / 2 - Real.log ε := by
      rw [h_e_def_3, Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hε.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) corollary_Q.ne',
        Real.log_exp, Real.log_exp]
      ring
    have h3 : Real.log b ≤ 0 := Real.log_nonpos corollary_Q.le hb1
    have h4 : Real.log (2 / ε) = Real.log 2 - Real.log ε := Real.log_div (by norm_num) hε.ne'
    rw [h2] at h1
    linarith
  have hml := h_max_ideal_prop τ ⌊(r : ℝ) * Δ⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r) (fourier_parity.trans hn1) (by linarith)
  have h_pos_zero_two : c1 * step_count_bound_bump_function_integral_bounds ε T Δ r ≤ η * partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) := by
    unfold partial_sum_up_to_beta phi_eval_at_threshold
    exact hml
  have h_sum_estimate : 0 < partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) := by
    have : 0 < c1 * (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) := mul_pos hc1 hnpos
    have h2 : 0 < η * partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) := lt_of_lt_of_le this h_pos_zero_two
    exact pos_of_mul_pos_right h2 hη.le
  have h_step_bound_2 : η * partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) ≤ step_count_bound_bump_function_integral_bounds ε T Δ r := by
    unfold partial_sum_up_to_beta phi_eval_at_threshold
    have h1 : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ ⌊(r : ℝ) * Δ⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r) k ≤
        (⌊β / η⌋₊ + 1) * (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) :=
            Finset.sum_le_sum fun k _ => (h_orthogonality_4 _ _ _ _).2
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h2 : η * (⌊β / η⌋₊ : ℝ) ≤ β := by
      have := Nat.floor_le (div_nonneg (hη.le.trans h_vanishing) hη.le)
      rw [le_div_iff₀ hη] at this
      linarith
    have h3 : η * ((⌊β / η⌋₊ : ℝ) + 1) ≤ 1 := by nlinarith
    calc η * _ ≤ η * ((⌊β / η⌋₊ + 1) * (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ)) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = (η * ((⌊β / η⌋₊ : ℝ) + 1)) * (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) := by ring
      _ ≤ 1 * (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) := mul_le_mul_of_nonneg_right h3 hnpos.le
      _ = _ := one_mul _
  exact ⟨hn1, hn2, fourier_parity.trans hn1, hn2.trans (by linarith), nonvanishing_log_representation, h_sum_estimate,
    h_pos_zero_two, h_step_bound_2⟩

end spectral_character_approximation.bump_function_integral_bounds
