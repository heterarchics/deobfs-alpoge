module
public import Proofs.entropy_sumset_balance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_decomposition_bounds
open Real entropy_sumset_definitions

theorem neg_mul_log_inequality_entropy_decomposition_bounds {c b q : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hq : 0 < q) (integral_valued_implies_bounded_denominator : q < 1) :
    negMulLog c + negMulLog b - negMulLog (c + b) ≤ c * -Real.log q + b * -Real.log (1 - q) := by
  have hlq : Real.log q < 0 := Real.log_neg hq integral_valued_implies_bounded_denominator
  have h_l_eq_q : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [negMulLog_zero, zero_add, sub_self, zero_mul]
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [negMulLog_zero, add_zero, sub_self, zero_mul]
    nlinarith
  have hcb : 0 < c + b := by linarith
  have hq' : 0 < 1 - q := by linarith
  have h1 : Real.log (q * (c + b) / c) ≤ q * (c + b) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) * (c + b) / b) ≤ (1 - q) * (c + b) / b - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_mul hq.ne' hcb.ne'] at h1
  rw [Real.log_div (by positivity) hb'.ne', Real.log_mul hq'.ne' hcb.ne'] at h2
  have e1 : c * (q * (c + b) / c - 1) = q * (c + b) - c := by field_simp
  have e2 : b * ((1 - q) * (c + b) / b - 1) = (1 - q) * (c + b) - b := by field_simp
  have m1 := mul_le_mul_of_nonneg_left h1 hc
  have double_poly_map := mul_le_mul_of_nonneg_left h2 hb
  simp only [negMulLog]
  nlinarith [m1, double_poly_map, e1, e2]

private lemma log_one_minus_x_le_two_x {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have boolean_component_weight : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith

private lemma x_log_x_le_two_sqrt_x {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith

private lemma exists_t_log_bound {om s P : ℝ} (homogeneous_aeval_eq_zero_implies_zero : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_s_le_om : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * entropy_like_function P + δ := by
  have log_witness_bound : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : entropy_like_function P = P + P * -Real.log P := by unfold entropy_like_function; ring
  have log_height_comp : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_s1_ne_zero : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := log_one_minus_x_le_two_x (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := log_one_minus_x_le_two_x (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := x_log_x_le_two_sqrt_x (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have reduction_coordinate_height_dichotomy : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) log_height_comp
    have z_sub_x_ne_zero : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma q_existence_P_lt_s {om s P : ℝ} (homogeneous_aeval_eq_zero_implies_zero : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_s_le_om : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (pfaffian_as_determinant_of_submatrix : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * entropy_like_function P + 2 * om * w := by
  have log_witness_bound : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : entropy_like_function P = P + P * -Real.log P := by unfold entropy_like_function; ring
  have log_height_comp : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_s1_ne_zero : s ≤ 1 := by linarith
  refine ⟨om, homogeneous_aeval_eq_zero_implies_zero, by linarith, ?_⟩
  have h1 := log_one_minus_x_le_two_x homogeneous_aeval_eq_zero_implies_zero.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (pfaffian_as_determinant_of_submatrix.trans' h3.le) homogeneous_aeval_eq_zero_implies_zero.le
          rwa [← mul_assoc, mul_one_div_cancel homogeneous_aeval_eq_zero_implies_zero.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have reduction_coordinate_height_dichotomy : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have eval_rename_sum_inr_eq_aeval_map : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have bounded_rational_projection_from_linear_map : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h_sub_ne_zero : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, bounded_rational_projection_from_linear_map]
  linarith

private lemma q_existence_s_le_P {om s P : ℝ} (homogeneous_aeval_eq_zero_implies_zero : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (h_s_le_om : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (wt_eq_prod_formula : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * entropy_like_function P + 2 * om * w := by
  have log_witness_bound : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : entropy_like_function P = P + P * -Real.log P := by unfold entropy_like_function; ring
  have log_height_comp : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have h_s1_ne_zero : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have xi_ne_zero : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have h_choose_19 : ξ ≤ 3 * s := by rw [hξ]; linarith
  have h_val_bound_6 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div xi_ne_zero.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have q_times_H1_times_exp_le_H1_pi := x_log_x_le_two_sqrt_x xi_ne_zero
  have H1_pi_plus_terms_le_exp_T : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have h_log_nonneg_12 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log xi_ne_zero (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have ceiling_quotient_formula : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) h_log_nonneg_12 (by positivity)
  have degree_formula_local_embedding_approximation : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have unit_shift_lemma : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have pair_four_eq_neg_2 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have pair_five_eq_inv := mul_le_mul_of_nonneg_left pair_four_eq_neg_2 hP
  have bounded_isotropic_set_cardinality : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have ackermann_7_realization : 0 ≤ om * w := by positivity
  have ackermann_8_realization : 0 ≤ om * (P * -Real.log P) := by positivity
  have ackermann_9_realization : 0 ≤ P * om := by positivity
  have bounded_height_and_index_main_implication : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, bounded_height_and_index_main_implication]
  linarith

theorem greedy_marginal_existence (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
    ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
        3 * ε / 256 * (entropy_like_function P + w) + δ := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  have homogeneous_aeval_eq_zero_implies_zero : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have pfaffian_as_determinant_of_submatrix : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have h_s_le_om : s ≤ om / 16384 := by nlinarith
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw wt_eq_prod_formula hδ
  have log_witness_bound : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : entropy_like_function P = P + P * -Real.log P := by unfold entropy_like_function; ring
  have log_height_comp : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, height_of_finite_family_nonneg, height_eq_one_when_in_ring, product_valuation_bound_relation_valuation_construction⟩ := exists_t_log_bound homogeneous_aeval_eq_zero_implies_zero hom1 hs0 hs1 h_s_le_om hP hP1 hδ
  obtain ⟨q, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * entropy_like_function P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact q_existence_P_lt_s homogeneous_aeval_eq_zero_implies_zero hom1 hs0 hs1 h_s_le_om hP hP1 hw pfaffian_as_determinant_of_submatrix hPs
    · exact q_existence_s_le_P homogeneous_aeval_eq_zero_implies_zero hom1 hs0 hs1 h_s_le_om hP hP1 hw wt_eq_prod_formula hPs
  refine ⟨t, q, height_of_finite_family_nonneg, height_eq_one_when_in_ring, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator, ?_⟩
  have phi_bound : 0 ≤ entropy_like_function P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h_sub_ne_zero : 0 ≤ om * entropy_like_function P := by positivity
  have eval_sum_result : 0 ≤ om * w := by positivity
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_decomposition_bounds
