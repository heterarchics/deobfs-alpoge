import Proofs.bezout_approximation_main
import Proofs.iterate_arithmetic_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField Module bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift)
open bounded_height_framework.V.number_field_p_adic_transfer (homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.finsupp_degree_bounds (finsupp_degree_eq finsupp_degree_eq_card_bound)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.matrix_word_data.iterate_arithmetic_bounds (iterate_sum_bound_iterate_arithmetic_bounds iterate_product_bound_iterate_arithmetic_bounds iterate_power_bound_iterate_arithmetic_bounds iterate_apply_bound iterate_factorial_bound iterate_self_bound)
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.bezout_approximation_main (main_bezout_theorem)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem lift_preserves_property_d_instance_parametrized_height_bounds_3 : lift_preserves_property_d_parametrized_height_bounds_3 := by
  intro f_is_additive cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := finsupp_degree_eq σ κ with hμ
  obtain ⟨c₀, c0_le_t1, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have h_k'_pos : 0 < k' := by
    have := hG.g_lower_bound_linear (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', h_wide_result, h_one_le_rho⟩ := wide (variable_index_type_number_field_p_adic_transfer α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn h_k'_pos
  set N := card (variable_index_type_number_field_p_adic_transfer α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have log_cubed_bound : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have valuation_extension_property_via_adjoin : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_kappa_le_g : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_left_inverse : card β ≤ G^[0] g := by show card β ≤ g; omega
  have card_le_g : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have q_times_H1_times_exp_le_H1_pi : 2 ≤ G^[2] g := iterate_self_bound hG 2
  have H1_pi_plus_terms_le_exp_T : 3 ≤ G^[3] g := iterate_self_bound hG 3
  have cp_log_q_times_H1_pi_le_q_times : 4 ≤ G^[4] g := iterate_self_bound hG 4
  have lm : m ≤ G^[2] g := (finsupp_degree_eq_card_bound σ κ).trans (iterate_power_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 1) hG h_kappa_le_g l1) card_le_g)
  have lcs : cs ≤ G^[3] g := iterate_apply_bound hG lm
  have sum_iterate_bound : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 5) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 3) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 2) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 1) hG log_cubed_bound ln) valuation_extension_property_via_adjoin) la) la') h_kappa_le_g) lE
  have h_lower_bound_5 : c₀ ≤ G^[7] g := c0_le_t1.trans (iterate_apply_bound hG sum_iterate_bound)
  have iterate_product_bound_2 : c₀ * k ≤ G^[8] g := iterate_product_bound_iterate_arithmetic_bounds hG h_lower_bound_5 valuation_extension_property_via_adjoin
  have lift_p_exists : W ≤ G^[5] g := iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 1) hG h_kappa_le_g valuation_extension_property_via_adjoin) lcs) q_times_H1_times_exp_le_H1_pi
  have upper_bound_val : Γ ≤ G^[11] g :=
    iterate_product_bound_iterate_arithmetic_bounds hG (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG q_times_H1_times_exp_le_H1_pi log_cubed_bound) (iterate_sum_bound_iterate_arithmetic_bounds (l := 10) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 9) hG iterate_product_bound_2
      (iterate_product_bound_iterate_arithmetic_bounds (l := 7) hG la' (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG lift_p_exists l1))) l1)
  have h_iterate_bound_2 : G g ≤ G^[1] g := iterate_apply_bound hG log_cubed_bound
  have ev_equals_valuation_of_delta : k + 1 ≤ G^[1] g := iterate_sum_bound_iterate_arithmetic_bounds hG valuation_extension_property_via_adjoin l1
  have h_iterate_product_bound : G g * (k + 1) ≤ G^[2] g := iterate_product_bound_iterate_arithmetic_bounds hG h_iterate_bound_2 ev_equals_valuation_of_delta
  have log_house : h ≤ G^[5] g := iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 2) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 1) hG log_cubed_bound log_cubed_bound) log_cubed_bound) cp_log_q_times_H1_pi_le_q_times
  have iterate_sum_bound : W + cs ≤ G^[6] g := iterate_sum_bound_iterate_arithmetic_bounds hG lift_p_exists lcs
  have def_index_map : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 16) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 15) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 14) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 13) hG
      (iterate_sum_bound_iterate_arithmetic_bounds (l := 12) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 11) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 10) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 9) hG iterate_product_bound_2 cp_log_q_times_H1_pi_le_q_times)
        (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG lE h_iterate_product_bound)) (iterate_product_bound_iterate_arithmetic_bounds (l := 6) hG q_times_H1_times_exp_le_H1_pi lift_p_exists)) lcs) valuation_extension_property_via_adjoin) h_iterate_product_bound)
      (iterate_product_bound_iterate_arithmetic_bounds (l := 7) hG lm iterate_sum_bound)) (iterate_factorial_bound (l := 3) hG lm)) log_house
  have is_upper_bound : k' ≤ G^[18] g :=
    iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_apply_bound (l := 13) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 12) hG sum_iterate_bound upper_bound_val)) def_index_map
  have h_bound_65 : card (variable_index_type_number_field_p_adic_transfer α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [variable_index_type_number_field_p_adic_transfer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have h_card_bound_13 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have card_bound_3 : card (variable_index_type_number_field_p_adic_transfer α β μ) ≤ G^[7] g := by
    rw [h_bound_65]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 1) hG lα h_left_inverse) (iterate_sum_bound_iterate_arithmetic_bounds (l := 6) hG H1_pi_plus_terms_le_exp_T (iterate_sum_bound_iterate_arithmetic_bounds (l := 5) hG lm
      (iterate_product_bound_iterate_arithmetic_bounds (l := 4) hG lm (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG lm q_times_H1_times_exp_le_H1_pi))))
  have h_card_bound_33 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [h_card_bound_13]
    exact iterate_sum_bound_iterate_arithmetic_bounds hG h_left_inverse (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG l1 (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG lm lm))
  have s_eq_lam : N ≤ G^[19] g :=
    iterate_sum_bound_iterate_arithmetic_bounds hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 10) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 9) hG (iterate_sum_bound_iterate_arithmetic_bounds (l := 8) hG card_bound_3 h_card_bound_33) ln) H1_pi_plus_terms_le_exp_T) is_upper_bound
  have h_g_le_z : G N ≤ G^[20] g := iterate_apply_bound hG s_eq_lam
  have h_iterate_bound_17 : G h ≤ G^[6] g := iterate_apply_bound hG log_house
  have complexification_tensor_lift : 2 * g * (cs + 1) ≤ G' g := hL.le (iterate_product_bound_iterate_arithmetic_bounds (l := 5) hG (iterate_product_bound_iterate_arithmetic_bounds (l := 3) hG q_times_H1_times_exp_le_H1_pi log_cubed_bound) (iterate_sum_bound_iterate_arithmetic_bounds (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (iterate_product_bound_iterate_arithmetic_bounds (l := 21) hG h_iterate_bound_17 h_g_le_z) (by norm_num)
  have h_one_le_g : 1 ≤ G h := (hG.g_lower_bound_linear h).trans' (by omega)
  have h_nonneg_pow : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_nonneg_pow (not_lt.1 hle)
    linarith
  have h_one_le_g_2 : (1 : ℝ) ≤ G h := by exact_mod_cast h_one_le_g
  have h_pos_7 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_delta_bound_4 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_rho_prime_pos (by linarith))
  have rho_cont_diff : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_rho_bound_2 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      h_pos_7.le
    rwa [one_div_mul_cancel h_pos_7.ne'] at this
  have h_main_hyp : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have rho_le_rho_prime : ρ ≤ ρ' := by nlinarith
  have one_le_pow_bound : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := complexification_tensor_lift
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have h_growth_conditions : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have h_pow_nonneg : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_pow_nonneg, mul_min_of_nonneg _ _ h_pow_nonneg]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_pos_7, one_mul]
      exact_mod_cast complexification_tensor_lift
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_wide_result (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_det_norm_lower_bound h_forall_b_y
  have j_squared_eq_neg_one : 0 ≤ J := by
    have h1 := ((f_is_additive F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.lift_scale_factor)) h_delta_bound_4.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, co_intertwining, homogeneous_form_eval_diophantine_approximation_main_2⟩ := main_bezout_theorem f_is_additive cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl h_one_le_rho (by exact_mod_cast one_le_pow_bound)
    h_growth_conditions h_delta_bound_4 rho_cont_diff h_rho_bound_2 h_main_hyp rho_le_rho_prime hr₀ F J γ' c z τ M hP hγ' h_det_norm_lower_bound h_forall_b_y
  exact ⟨H, hH, hhom, fun i => (co_intertwining i).trans (mul_le_mul_of_nonneg_right hr₀r j_squared_eq_neg_one), homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
