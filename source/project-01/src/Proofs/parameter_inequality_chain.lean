import Proofs.tower_equidistribution_conjectures

namespace bounded_height_framework_2.power_of_two_bounds_2

private theorem real_inequality_chain_for_parameters (b n : ℕ) (a e σ : ℝ) (hb' : (1 : ℝ) ≤ b) (hn' : (1 : ℝ) ≤ n)
    (he0 : 0 < e) (he : e ≤ 1 / 4) (ha : 3 ≤ a) (hσ : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ) :
    80 * b ≤ e / (2 * b) * (e / (2 * b) / (n * a) * σ) ∧
    8 * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) ≤ e / (2 * b) / (n * a) * σ ∧
    2 * b * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) = e * (e / (2 * b) / (n * a) * σ) ∧
    24 * (e / (2 * b) / (n * a) * σ) ≤ σ ∧ 3 * σ ≤ n * a * σ ∧
    8 * b * (n * a * σ * (e / (2 * b) / (n * a) * σ)) ≤ σ ^ 2 ∧ 1000 * b * n ≤ σ ∧
    b * (σ ^ 2 + e / (2 * b) * (e / (2 * b) / (n * a) * σ) + 2) < σ ^ 3 := by
  set N := e / (2 * b) / (n * a) * σ with card_def_2
  set Δ := e / (2 * b) * N with delta_le_n
  have corollary_Q : (0 : ℝ) < b := by linarith
  have ha0 : 0 < a := by linarith
  have hna : (3 : ℝ) ≤ n * a := by nlinarith
  have hK : 320 * (b : ℝ) ^ 3 * n * a ≤ e ^ 2 * σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have h_sigma_exists_2 : 0 < σ := by
    have : 0 < e ^ 2 * σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN : N = e * σ / (2 * b * (n * a)) := by rw [card_def_2]; field_simp
  have hΔ : Δ = e ^ 2 * σ / (4 * b ^ 2 * (n * a)) := by rw [delta_le_n, card_def_2]; field_simp; ring
  have valuation_bound_submodule : 0 ≤ N := by positivity
  have hu : e / (2 * b) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_scale_bound_3 : 24 * N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' h_sigma_exists_2.le]
  have h_growth_bound_12 : (b : ℝ) ≤ b ^ 3 := by nlinarith
  have h_sigma_bound_5 : 15360 * (b : ℝ) * n ≤ σ := by
    have e2_intertwining : e ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * (320 * (b : ℝ) ^ 3 * n * a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right e2_intertwining h_sigma_exists_2.le]
    nlinarith [mul_le_mul_of_nonneg_right h_growth_bound_12 (by positivity : (0 : ℝ) ≤ n)]
  have h_delta_le_n : 8 * Δ ≤ N := by rw [delta_le_n]; nlinarith
  refine ⟨?_, h_delta_le_n, ?_, h_scale_bound_3, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [delta_le_n]; field_simp
  · rw [hN]
    have : n * a * σ * (e * σ / (2 * b * (n * a))) = e * σ ^ 2 / (2 * b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ b * σ ^ 2)]
  · have hσ1 : 15360 * (b : ℝ) ≤ σ := by nlinarith
    have delta_ne_zero_2 : Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 h_sigma_exists_2.le]

theorem parameter_inequality_conjecture_power_of_two_bounds_2 : parameter_inequality_conjecture_power_of_two_bounds_3 := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact real_inequality_chain_for_parameters b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ

end bounded_height_framework_2.power_of_two_bounds_2
