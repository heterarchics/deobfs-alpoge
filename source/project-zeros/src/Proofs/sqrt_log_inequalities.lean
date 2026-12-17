module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sqrt_log_inequalities

theorem square_leq_implies_leq {u v : ℝ} (boolean_component_weight : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrt_le_of_le_sq_sqrt_log_inequalities {t v : ℝ} (boolean_component_weight : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact square_leq_implies_leq boolean_component_weight (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact boolean_component_weight

theorem sqrt_bound_product {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem log_le_two_sqrt_sqrt_log_inequalities {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem log_sq_le_four_x {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_le_two_sqrt_sqrt_log_inequalities (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem asymptotic_sqrt_log_bound (d carlson_lucks_ideal hilbert_irreducibility_condition : ℝ) (hd : 0 ≤ d) (quotient_group_bound : 0 ≤ carlson_lucks_ideal) (h_param_14 : 0 ≤ hilbert_irreducibility_condition) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq zmod_q_independence m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + carlson_lucks_ideal * Real.log x →
      0 ≤ zmod_q_independence → zmod_q_independence ≤ hilbert_irreducibility_condition * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * zmod_q_independence + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have h_q_in_omega_set := mul_nonneg hd quotient_group_bound
  have h_d_exists := mul_nonneg hd h_param_14
  refine ⟨8 * d * (5 + 3 * carlson_lucks_ideal) + 4 * (5 * d * hilbert_irreducibility_condition + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq zmod_q_independence m h_log_pos_6 hlq h_log_nonneg_39 h_l_ne_zero_2 hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have rank_subset_le : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have linear_le_tower : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_l_eq_q : lq ≤ 1 + carlson_lucks_ideal * x := by have := mul_le_mul_of_nonneg_left rank_subset_le quotient_group_bound; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * carlson_lucks_ideal) * x := by nlinarith
  have h_x_le_pow8 : 8 * d * (5 + 3 * carlson_lucks_ideal) ≤ x := by nlinarith
  have h_is_integral_14 : 4 * (5 * d * hilbert_irreducibility_condition + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * carlson_lucks_ideal) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * carlson_lucks_ideal) * x ≤ x * x := mul_le_mul_of_nonneg_right h_x_le_pow8 hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := sqrt_le_of_le_sq_sqrt_log_inequalities (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_max_lt_chain : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (log_sq_le_four_x hx1) hx0.le
    nlinarith
  have h_bound_le_cond : zmod_q_independence ≤ hilbert_irreducibility_condition * x := le_trans h_l_ne_zero_2 (mul_le_mul_of_nonneg_left rank_subset_le h_param_14)
  have hR : d * m * zmod_q_independence + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * zmod_q_independence ≤ d * (5 * x ^ 2) * (hilbert_irreducibility_condition * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_max_lt_chain hd) h_bound_le_cond h_log_nonneg_39 (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * hilbert_irreducibility_condition + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right h_is_integral_14 (pow_nonneg hx0.le 3)
    nlinarith
  have h_has_fderiv_2 : Real.sqrt (d * m * zmod_q_independence + 1) ≤ x ^ 2 / 2 := sqrt_le_of_le_sq_sqrt_log_inequalities (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end spectral_character_approximation.sqrt_log_inequalities

end
