module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sq_inequality_main_bound

theorem square_leq_implies_leq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem main_inequality_bound_sq_inequality_main_bound {k σ' Y field_bound_b_exponential full_theorem_hypotheses_bundle w_val_5 schwarz_form_and_metric_smoothness NF o ε T M Θ c Pl lo hi ϖ q g degree_bound_structure Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (h_length_bound_2 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1) (o_le_inv_t : o * T ^ 10 ≤ ε)
    (log_height_nonneg : 0 ≤ Y) (h_norm_bound_63 : Y ≤ field_bound_b_exponential) (h_field_bound_3 : field_bound_b_exponential ≤ T) (h_log_height_nonneg_4 : 0 ≤ full_theorem_hypotheses_bundle) (h_norm_le_t : full_theorem_hypotheses_bundle ≤ T) (h_nonneg_9 : 0 ≤ w_val_5) (block_action_eq : w_val_5 ≤ full_theorem_hypotheses_bundle)
    (h_smoothness_nonneg : 0 ≤ schwarz_form_and_metric_smoothness) (valuation_le_t : schwarz_form_and_metric_smoothness ≤ T)
    (p_j_eq_two_false : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (field_bound_sq : field_bound_b_exponential ^ 2 ≤ 2 * M * Θ) (h_apply_5 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (h_varpi_ne_zero : 0 ≤ ϖ) (h_lo_le_one : 1 ≤ lo) (h_bound_70 : lo ≤ hi) (lo_bound_4 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (h_gen_bound : g ≤ o)
    (h_nf_nonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) + (lo * schwarz_form_and_metric_smoothness + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_e0_pos : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * degree_bound_structure - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * field_bound_b_exponential) +
          o * (k * (σ' * (w_val_5 + o)) + lo * (schwarz_form_and_metric_smoothness + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * degree_bound_structure - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have transition_matrix_existence : 0 ≤ k := by linarith
  have h_sigma_exists : 0 ≤ σ' := by linarith
  have b_exp_nonneg : 0 ≤ field_bound_b_exponential := log_height_nonneg.trans h_norm_bound_63
  have h_card_bound_25 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 h_o_nonneg
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_covering : Y ≤ T := h_norm_bound_63.trans h_field_bound_3
  have h_det_norm_lower_bound : 2 * Pl + 14 * (k + 1) * field_bound_b_exponential + lo * q * field_bound_b_exponential + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases p_j_eq_two_false with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_apply_5
      have hY : field_bound_b_exponential = 0 :=
        le_antisymm (square_leq_implies_leq b_exp_nonneg le_rfl (by linarith [field_bound_sq])) b_exp_nonneg
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have omega1_relation : 0 ≤ M := by linarith
      have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt omega1_relation
      have h_s1_ne_zero : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 h_s1_ne_zero
          _ = M := Real.mul_self_sqrt omega1_relation
      have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have zero_character_bounded_denominator : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 h_cast_nonneg_4) h_varpi_ne_zero
      have h_one_le_prod_5 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have h_field_bound : field_bound_b_exponential ≤ 2 * M * Θ := by
        rcases le_total field_bound_b_exponential 1 with h | h
        · linarith
        · have : field_bound_b_exponential ≤ field_bound_b_exponential ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have h_prime_le_2 : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 mf_height_exponent_bound h_cast_nonneg_4 omega1_relation
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 h_varpi_ne_zero
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have q_bound_exponential : q * field_bound_b_exponential ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * field_bound_b_exponential) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * field_bound_b_exponential) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * field_bound_b_exponential ^ 2 := by
            calc (q * field_bound_b_exponential) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * field_bound_b_exponential ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * field_bound_b_exponential ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * field_bound_b_exponential ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left field_bound_sq (by positivity)
          have coeff_zero_eq : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left coeff_zero_eq (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have eval_rename_sum_inr_eq_aeval_map : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [eval_rename_sum_inr_eq_aeval_map]
          linarith
        exact square_leq_implies_leq             (mul_nonneg zero_character_bounded_denominator b_exp_nonneg) (by linarith) hsq
      have apply_monotone_id : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul h_bound_70 h_prime_le_2 zero_character_bounded_denominator (by linarith)
      have lo_q_le_hi_bound : lo * (q *    field_bound_b_exponential) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul h_bound_70 q_bound_exponential (mul_nonneg zero_character_bounded_denominator b_exp_nonneg) (by linarith)
      have h_base_change_pos : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg h_lo_nonneg_2 zero_character_bounded_denominator) h_eq_image
      have h_scaled_bound_ineq : (k + 1) * field_bound_b_exponential ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) h_field_bound b_exp_nonneg (by linarith)
      have h_m_theta_le_m_sq : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left mf_height_exponent_bound omega1_relation
      have h_mul_le_mul_10 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left h_m_theta_le_m_sq transition_matrix_existence
      have h_w_nonneg_2 : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have h_mul_in_ideal : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right omega1_relation (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have s_comp_c_eq := mul_le_mul_of_nonneg_right hc h_w_nonneg_2
      have entropy_nonneg : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have c_in_span := mul_le_mul_of_nonneg_right hc entropy_nonneg
      have reduction_coordinate_height_dichotomy : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have h_weight : lo * q * field_bound_b_exponential = lo * (q * field_bound_b_exponential) := by ring
      rw [reduction_coordinate_height_dichotomy, h_weight]
      linarith
  have h_lo_le_k_sigma : lo ≤ k * σ' / 4 := by linarith
  have h_lo_bound : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right h_lo_le_k_sigma h_o_nonneg
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left h_gen_bound h_lo_nonneg_2) h_lo_bound
  have h_rank_nonneg : 0 ≤ lo * g := mul_nonneg h_lo_nonneg_2 hg0
  have from_membership : k + 1 ≤ 2 * k := by linarith
  have h_k_plus_one_le : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right from_membership (mul_nonneg h_sigma_exists h_o_nonneg)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul h_k_plus_one_le hlg h_rank_nonneg (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * field_bound_b_exponential ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h h_field_bound_3 b_exp_nonneg (by positivity)
  have hS2 : k * σ' * o * field_bound_b_exponential ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_field_bound_3 hU
  have det_diophantine : lo * o * field_bound_b_exponential ≤ k * σ' * o / 4 * T := mul_le_mul h_lo_bound h_field_bound_3 b_exp_nonneg (by positivity)
  have h_bound_le_t : k * σ' * o * (w_val_5 + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h_fiber_condition : lo * o * (schwarz_form_and_metric_smoothness + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul h_lo_bound (by linarith) (by linarith) (by positivity)
  have h_sum_le_l : o ≤ k * σ' * o := le_mul_of_one_le_left h_o_nonneg h_card_bound_25
  have ring_hom_row_transfer_2 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr h_covering log_height_nonneg h_o_nonneg
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right h_sum_le_l (by linarith)
    linarith
  have nf_upper_bound : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * full_theorem_hypotheses_bundle ≤ k * σ' * T := mul_le_mul_of_nonneg_left h_norm_le_t hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 h_eq_image
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right transition_matrix_existence hσ
    have h4 : lo * schwarz_form_and_metric_smoothness ≤ k * σ' / 4 * T := mul_le_mul h_lo_le_k_sigma valuation_le_t h_smoothness_nonneg (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_card_bound_25
    have e1 : k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) = k * σ' * full_theorem_hypotheses_bundle + k * σ' * o + 4 * k := by ring
    linarith
  have c6_norm_bound : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul nf_upper_bound he₀ h_e0_pos (by positivity)
  have h_pair_data : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_e0_pos he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left h_o_nonneg h_eq_image
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have h_mul_le_2 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_covering hU
  have mul_le_chain : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg h_covering log_height_nonneg (by positivity)
  have y_scaled_bound : (k + 1) * Y ≤ (k + 1) * field_bound_b_exponential := mul_le_mul_of_nonneg_left h_norm_bound_63 (by linarith)
  have poly_ineq_2 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have cast_expansion_eq : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ analytic_approx (by norm_num)))
  have t_plus_s1_ne : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right cast_expansion_eq (sq_nonneg T)
      _ = T ^ 10 := by ring
  have extension_defect := mul_le_mul_of_nonneg_left poly_ineq_2 hU
  have threshold_bound_indexing_construction := mul_le_mul_of_nonneg_left t_plus_s1_ne hU
  have h_cubic : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left o_le_inv_t hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, h_det_norm_lower_bound, hS1, hS2, det_diophantine, h_bound_le_t, h_fiber_condition, ring_hom_row_transfer_2, c6_norm_bound, h_pair_data, h_mul_le_2, mul_le_chain, y_scaled_bound, extension_defect, threshold_bound_indexing_construction, h_cubic]

end spectral_character_approximation.global_zeta_properties.sq_inequality_main_bound
