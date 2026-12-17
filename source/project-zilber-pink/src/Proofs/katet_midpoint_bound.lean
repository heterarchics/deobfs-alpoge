module
public import Proofs.midpoint_distance_inequalities

@[expose] public section

open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space

theorem metric_space_triple_midpoint_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (A B F : X) {T : ℝ} (hT : 100 ≤ T)
    (hA : p_adic_norm_formula A ^ 2 ≤ T + 1) (hB : p_adic_norm_formula B ^ 2 ≤ T + 1)
    (hΔ : fin_sum_inclusion (A ⊞₂ B) F - fin_sum_inclusion A F - fin_sum_inclusion B F ≤ 3 * (T ^ 20)⁻¹) :
    dist ((A ⊞₂ (⌈T ^ 3⌉₊ : ℝ≥0) • F) ⊞₂ (B ⊞₂ (⌈T ^ 3⌉₊ : ℝ≥0) • F))
      ((A ⊞₂ B) ⊞₂ (2 * ⌈T ^ 3⌉₊ : ℝ≥0) • F) ≤ (T ^ 3)⁻¹ / 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with h_r_def
  set d := dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) with d_finrank
  have moller_character_formula : 0 ≤ d := dist_nonneg
  have hr : (r : ℝ) ≤ T ^ 3 + 1 := by
    rw [h_r_def, NNReal.coe_natCast]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hnA : p_adic_norm_formula A ≤ √(T + 1) := Real.le_sqrt_of_sq_le hA
  have hnB : p_adic_norm_formula B ≤ √(T + 1) := Real.le_sqrt_of_sq_le hB
  have hAB : dist A B ≤ 2 * √(T + 1) := by
    have h1 : dist A B ≤ dist A 0 + dist 0 B := dist_triangle A 0 B
    have h2 : dist A 0 = p_adic_norm_formula A := rfl
    have h3 : dist 0 B = p_adic_norm_formula B := by rw [dist_comm]; rfl
    linarith
  have log_bound_2 := shifted_midpoint_distance_bound_additive_combinatorics_sieve_3 A B F r
  rw [← d_finrank] at log_bound_2
  have hq : (r : ℝ) * (fin_sum_inclusion (A ⊞₂ B) F - fin_sum_inclusion A F - fin_sum_inclusion B F) ≤ (T ^ 3 + 1) * (3 * (T ^ 20)⁻¹) := by
    have h1 : (r : ℝ) * (fin_sum_inclusion (A ⊞₂ B) F - fin_sum_inclusion A F - fin_sum_inclusion B F) ≤ (r : ℝ) * (3 * (T ^ 20)⁻¹) :=
      mul_le_mul_of_nonneg_left hΔ hr0
    have h2 : (r : ℝ) * (3 * (T ^ 20)⁻¹) ≤ (T ^ 3 + 1) * (3 * (T ^ 20)⁻¹) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    linarith
  have hs := Real.sqrt_le_sqrt hq
  have hsq : d ^ 2 ≤ 8 * √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) := by
    have h1 : 4 * dist A B * √((r : ℝ) * (fin_sum_inclusion (A ⊞₂ B) F - fin_sum_inclusion A F - fin_sum_inclusion B F)) ≤
        4 * (2 * √(T + 1)) * √((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hAB (by norm_num)) hs (Real.sqrt_nonneg _) (by positivity)
    have h2 : 4 * (2 * √(T + 1)) * √((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) =
        8 * √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ T + 1 by positivity) ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))]; ring
    linarith
  have implies_chain_step : (100 : ℝ) * T ^ 3 ≤ T ^ 4 := by
    have := mul_le_mul_of_nonneg_right hT (pow_nonneg valuation_subring_integral.le 3)
    calc (100 : ℝ) * T ^ 3 ≤ T * T ^ 3 := this
      _ = T ^ 4 := by ring
  have h_t_le_cube : T ≤ T ^ 3 := by
    have h1 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    calc T ≤ T * T ^ 2 := le_mul_of_one_le_right valuation_subring_integral.le h1
      _ = T ^ 3 := by ring
  have coefficients_realizable_as_mvpolynomials : (T + 1) * (T ^ 3 + 1) ≤ 2 * T ^ 4 := by linarith [implies_chain_step, h_t_le_cube]
  have cumulative_implication_4 : (6144 : ℝ) ≤ T ^ 4 := by
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at this
    linarith
  have hy : (T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) ≤ ((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2 := by
    have e1 : (T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) = 3 * ((T + 1) * (T ^ 3 + 1)) / T ^ 20 := by
      field_simp
    have e2 : ((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2 = 1 / (1024 * T ^ 12) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have pow_k_eq_16 : 3 * ((T + 1) * (T ^ 3 + 1)) * (1024 * T ^ 12) ≤ 6144 * T ^ 16 := by
      have := mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials (show 0 ≤ 3 * 1024 * T ^ 12 by positivity)
      nlinarith [this]
    have h_pow_le_pow_30 : 6144 * T ^ 16 ≤ T ^ 4 * T ^ 16 := mul_le_mul_of_nonneg_right cumulative_implication_4 (by positivity)
    have : T ^ 4 * T ^ 16 = 1 * T ^ 20 := by ring
    linarith
  have hsy : √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) ≤ (((T ^ 3)⁻¹ / 2) ^ 2) / 8 := by
    calc √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) ≤ √(((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2) :=
          Real.sqrt_le_sqrt hy
      _ = (((T ^ 3)⁻¹ / 2) ^ 2) / 8 := Real.sqrt_sq (by positivity)
  have modular_difference_expression_derivative : d ^ 2 ≤ ((T ^ 3)⁻¹ / 2) ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ moller_character_formula (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp modular_difference_expression_derivative

end additive_combinatorics_sieve
