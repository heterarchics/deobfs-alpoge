module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.linear_and_quadratic_sum_bounds

theorem nf_bound_by_linear_combination {k σ' full_theorem_hypotheses_bundle schwarz_form_and_metric_smoothness o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (h_witness_59 : full_theorem_hypotheses_bundle ≤ T) (h_smoothness_nonneg : 0 ≤ schwarz_form_and_metric_smoothness)
    (h_log_height_nonneg_4 : schwarz_form_and_metric_smoothness ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (h_lo_nonneg_2 : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) + (lo * schwarz_form_and_metric_smoothness + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * full_theorem_hypotheses_bundle + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have h_finrank_sum_eq : k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * schwarz_form_and_metric_smoothness ≤ k * σ' / 4 * T := mul_le_mul hlo h_log_height_nonneg_4 h_smoothness_nonneg (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem sum_bound_by_scaled_product {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem ratio_bound_eight {o k T l Λ : ℝ} (hk : 0 ≤ k) (h_length_bound_2 : k + 1 ≤ T) (h_last_bound_3 : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl h_last_bound_3 (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end spectral_character_approximation.global_zeta_properties.linear_and_quadratic_sum_bounds
