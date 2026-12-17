module

public import Proofs.exponential_power_bounds

@[expose] public section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.theta_power_chain_bounds

theorem log_product_lower_bound_theta_power_chain_bounds {h T : ℝ} (hh : 1 ≤ h) (hT : 100 ≤ T) : 1 ≤ Real.log (h * T) := by
  rw [Real.le_log_iff_exp_le (mul_pos (by linarith) (by linarith))]
  have := Real.exp_one_lt_d9
  nlinarith

theorem sqrt_small_value_bounds {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10000) : Real.sqrt η ≤ 1 / 100 ∧ η ≤ Real.sqrt η := by
  have hs : Real.sqrt η ≤ 1 / 100 := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨hs, ?_⟩
  have := Real.mul_self_sqrt h0.le
  have := Real.sqrt_nonneg η
  nlinarith

theorem epsilon_s_times_nq_bound {ε s n q C : ℝ} (hε0 : 0 ≤ ε) (hs : 0 ≤ s) (hn : 1 ≤ n) (hq : 20 * n ≤ q) (hC : C ≤ n)
    (h : (ε + s) * n * q ^ 2 ≤ n ^ 2) : C * ε ≤ 1 / 400 := by
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have q_bracket_bound : ε * n * q ^ 2 ≤ n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) quadratic_form_real_part_nonnegativity) (sq_nonneg _)) h
  have pm_identity : ε * n * (20 * n) ^ 2 ≤ ε * n * q ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq 2) (mul_nonneg hε0 quadratic_form_real_part_nonnegativity)
  have ev_negation_identity : ε * (400 * n) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have four_arg_typed_product : ε * (400 * n) ≤ 1 := le_of_mul_le_mul_right ev_negation_identity (pow_pos (by linarith) 2)
  nlinarith [mul_le_mul_of_nonneg_right hC hε0]

theorem lower_bound_times_p {lo C n a q q₁ L : ℝ} (l_pos : 0 < L) (complexification_tensor_lift : L ≤ 1) (hc_le_n : 0 ≤ C * n) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hdiff : q - q₁ ≤ C * n) (hlo : lo + (C + 20) * n + 4 * a ≤ q * L) : lo ≤ (q₁ - 3 * a - 8 * n) * L := by
  have h1 : (q - C * n) * L ≤ q₁ * L := mul_le_mul_of_nonneg_right (by linarith) l_pos.le
  have h2 : (3 * a + 8 * n) * L ≤ 3 * a + 8 * n := mul_le_of_le_one_right (by linarith) complexification_tensor_lift
  have h3 : C * n * L ≤ C * n := mul_le_of_le_one_right hc_le_n complexification_tensor_lift
  nlinarith

theorem map_contracting {S D C h W ρ X Θ : ℝ} (hΘ : 100 ≤ Θ) (hS0 : 0 ≤ S) (hS : S ≤ 2 * Θ) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) (valuation_compat_3 : 0 ≤ C) (h_c_le_theta : C ≤ Θ) (hh : 0 ≤ h) (h_w_nonneg_2 : 0 ≤ W) (hW : W ≤ Θ) (h_delta_bound_3 : 0 ≤ ρ)
    (hρ : ρ ≤ 2 * Θ) (h_log_height_nonneg_4 : 0 ≤ X) (hX : X ≤ 2 * Θ) :
    0 ≤ S * D + C * h * W * ρ * X ∧ S * D + C * h * W * ρ * X + h ≤ h * Θ ^ 6 := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have t1 : S * D ≤ 2 * Θ * (h * Θ) := mul_le_mul hS hD hD0 (by linarith)
  have p1 : 0 ≤ C * h := mul_nonneg valuation_compat_3 hh
  have p2 : 0 ≤ C * h * W := mul_nonneg p1 h_w_nonneg_2
  have two_pow_le_ack_three : 0 ≤ C * h * W * ρ := mul_nonneg p2 h_delta_bound_3
  have t2 : C * h * W * ρ * X ≤ Θ * h * Θ * (2 * Θ) * (2 * Θ) := by
    have a1 := mul_le_mul_of_nonneg_right h_c_le_theta hh
    have a2 := mul_le_mul a1 hW h_w_nonneg_2 (mul_nonneg h_cast_nonneg_4 hh)
    have a3 := mul_le_mul a2 hρ h_delta_bound_3 (mul_nonneg (mul_nonneg h_cast_nonneg_4 hh) h_cast_nonneg_4)
    exact mul_le_mul a3 hX h_log_height_nonneg_4 (mul_nonneg (mul_nonneg (mul_nonneg h_cast_nonneg_4 hh) h_cast_nonneg_4) (by linarith))
  refine ⟨add_nonneg (mul_nonneg hS0 hD0) (mul_nonneg two_pow_le_ack_three h_log_height_nonneg_4), ?_⟩
  have mf_height_exponent_bound : 10000 ≤ Θ ^ 2 := by nlinarith
  have theta_pow_four_pos : 0 ≤ h * Θ ^ 4 := mul_nonneg hh (by positivity)
  have ceiling_quotient_formula : h * Θ ^ 4 * 10000 ≤ h * Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_left mf_height_exponent_bound theta_pow_four_pos
  have degree_formula_local_embedding_approximation : h * 1 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hh
  have unit_shift_lemma : h * Θ ^ 2 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hh
  nlinarith

theorem weighted_expression_bounded_by_theta_700 {N D Y C h W n ε E Θ : ℝ} (hΘ : 100 ≤ Θ) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ Θ ^ 451)
    (hD : D ≤ h * Θ ^ 6) (hY : 0 ≤ Y) (valuation_compat_3 : 0 ≤ C) (hC : C ≤ Θ) (hh : 0 ≤ h) (h_w_nonneg_2 : 0 ≤ W) (hW : W ≤ Θ)
    (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (h_e_eq_zero : 0 ≤ E) (hE : E ≤ Θ) :
    N * (D - Y) + C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ h * Θ ^ 700 := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have hecke_Hv_satisfies_condition : 0 ≤ h * Θ ^ 6 := mul_nonneg hh (by positivity)
  have p1 : N * (D - Y) ≤ Θ ^ 451 * (h * Θ ^ 6) :=
    (mul_le_mul_of_nonneg_left (by linarith) valuation_bound_submodule_2).trans (mul_le_mul_of_nonneg_right hN hecke_Hv_satisfies_condition)
  have a1 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hn 2
  have a2 : ε * n * E ^ 2 ≤ 1 * Θ * Θ ^ 2 :=
    mul_le_mul (mul_le_mul hε hn quadratic_form_real_part_nonnegativity zero_le_one) (pow_le_pow_left₀ h_e_eq_zero hE 2) (sq_nonneg _) (by positivity)
  have a3 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : n ^ 2 + ε * n * E ^ 2 ≤ 2 * Θ ^ 3 := by nlinarith
  have ackermann_bound_by_A : 0 ≤ n ^ 2 + ε * n * E ^ 2 := by positivity
  have p2 : C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ Θ * h * Θ * Θ ^ 451 * (2 * Θ ^ 3) := by
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_right hC hh
    have choice_a_n1_bound := mul_le_mul choice_2_aI1_n1_le_k0_2T hW h_w_nonneg_2 (mul_nonneg h_cast_nonneg_4 hh)
    have card_le_two_pow_T := mul_le_mul choice_a_n1_bound hN valuation_bound_submodule_2 (mul_nonneg (mul_nonneg h_cast_nonneg_4 hh) h_cast_nonneg_4)
    exact mul_le_mul card_le_two_pow_T a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A (by positivity)
  have k : Θ ^ 457 + 2 * Θ ^ 456 ≤ Θ ^ 700 := by
    have e1 : Θ ^ 457 = Θ ^ 456 * Θ := pow_succ _ _
    have e2 : Θ ^ 458 = Θ ^ 456 * Θ ^ 2 := by ring
    have c1 : Θ ^ 456 * Θ + 2 * Θ ^ 456 ≤ Θ ^ 456 * Θ ^ 2 := by
      have : 0 ≤ Θ ^ 456 := by positivity
      have q : Θ + 2 ≤ Θ ^ 2 := by nlinarith
      calc Θ ^ 456 * Θ + 2 * Θ ^ 456 = Θ ^ 456 * (Θ + 2) := by ring
        _ ≤ Θ ^ 456 * Θ ^ 2 := mul_le_mul_of_nonneg_left q this
    have c2 : Θ ^ 458 ≤ Θ ^ 700 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    calc Θ ^ 457 + 2 * Θ ^ 456 = Θ ^ 456 * Θ + 2 * Θ ^ 456 := by rw [e1]
      _ ≤ Θ ^ 456 * Θ ^ 2 := c1
      _ = Θ ^ 458 := by ring
      _ ≤ Θ ^ 700 := c2
  have k' := mul_le_mul_of_nonneg_left k hh
  nlinarith

theorem theta_o_power_chain_inequalities {Θ T o s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_theta_pow_bound_2 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ)) (h_o_nonneg : 0 ≤ o)
    (ho : o ≤ T ^ (-(13 / 20 : ℝ))) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    Θ * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤
      Θ ^ 300 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have key : ∀ x, x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ)) →
      x ≤ T ^ (-(1 / 2 : ℝ)) := fun x hx => power_and_exponential_bounds.bound_N_times_T_inv hΘ hT h_theta_pow_bound_2 hx
  have ha0 : 0 ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have corollary_Q : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  generalize T ^ (-(13 / 20 : ℝ)) = a at *
  generalize T ^ (-(9 / 10 : ℝ)) = b at *
  have theta_le_pow : Θ ≤ Θ ^ 227 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have h_one_le_pow_33 : 1 ≤ Θ ^ 226 := one_le_pow₀ h_defect_lower_bound
  have h_theta_pow : Θ ^ 227 = Θ ^ 226 * Θ := pow_succ _ _
  have h_int_part_zero : Θ * o ≤ Θ * a := mul_le_mul_of_nonneg_left ho h_cast_nonneg_4
  have combined_param_result : Θ * a ≤ Θ ^ 227 * a := mul_le_mul_of_nonneg_right theta_le_pow ha0
  have hb : b ≤ Θ ^ 226 * b := by nlinarith
  have h2 : Θ * o + b + b ≤ Θ ^ 227 * a + 3 * Θ ^ 226 * b := by nlinarith
  have h3 : s * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * o + b + b) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  refine ⟨key _ (by linarith), key _ h2, key _ ?_, ?_⟩
  · have : Θ ^ 226 * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * a + b + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Θ ^ 226 * (Θ * a + b + b) = Θ ^ 227 * a + 2 * (Θ ^ 226 * b) := by rw [h_theta_pow]; ring
    nlinarith
  · have e : Θ ^ 226 * (Θ * o + b + b) = Θ ^ 227 * o + 2 * (Θ ^ 226 * b) := by rw [h_theta_pow]; ring
    have h_pow_le_pow_58 : Θ ^ 227 ≤ Θ ^ 300 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have pow_four_le_two_pow : 4 * Θ ^ 226 ≤ Θ ^ 227 := by rw [h_theta_pow]; nlinarith
    have q_bracket_bound : Θ ^ 227 * o ≤ Θ ^ 300 * o := mul_le_mul_of_nonneg_right h_pow_le_pow_58 h_o_nonneg
    have pm_identity : 4 * Θ ^ 226 * b ≤ Θ ^ 300 * b := mul_le_mul_of_nonneg_right (pow_four_le_two_pow.trans h_pow_le_pow_58) corollary_Q
    nlinarith

theorem limit_is_lipschitz {n δ δ₁ η s C : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁) (hs : 0 ≤ s) (hη : η ≤ s)
    (hC : 600 ≤ C) :
    Real.sqrt (30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η)) ≤ Real.sqrt (C * n * (δ + δ₁ + s)) := by
  apply Real.sqrt_le_sqrt
  have hX : 0 ≤ n * (δ + δ₁ + s) := mul_nonneg hn (by linarith)
  have ceiling_quotient_formula : 30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η) ≤ 480 * (n * (δ + δ₁ + s)) := by
    have : 2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η ≤ 16 * (δ + δ₁ + s) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have degree_formula_local_embedding_approximation : 480 * (n * (δ + δ₁ + s)) ≤ C * (n * (δ + δ₁ + s)) := mul_le_mul_of_nonneg_right (by linarith) hX
  calc _ ≤ 480 * (n * (δ + δ₁ + s)) := ceiling_quotient_formula
    _ ≤ C * (n * (δ + δ₁ + s)) := degree_formula_local_embedding_approximation
    _ = C * n * (δ + δ₁ + s) := by ring

theorem nsmul_2 {Θ T N s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_theta_bound_4 : Θ ^ 460 ≤ T ^ (1 / 2000 : ℝ)) (valuation_bound_submodule_2 : 0 ≤ N)
    (hN : N ≤ Θ ^ 451) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    N ≤ T ^ (1 / 2000 : ℝ) ∧ (Θ ^ 18) ^ 13 * s ≤ Θ ^ 700 ∧ (Θ ^ 18) ^ 11 * N ≤ Θ ^ 700 ∧
      2 * N * T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_pow_le_pow_42 : Θ ^ 451 ≤ Θ ^ 460 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  refine ⟨hN.trans (h_pow_le_pow_42.trans h_theta_bound_4), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    calc Θ ^ (18 * 13) * s ≤ Θ ^ (18 * 13) * Θ ^ 226 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Θ ^ 460 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  · rw [← pow_mul]
    calc Θ ^ (18 * 11) * N ≤ Θ ^ (18 * 11) * Θ ^ 451 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Θ ^ 649 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  · have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; norm_num
    have h_pow_succ_2 : Θ ^ 452 = Θ ^ 451 * Θ := pow_succ _ _
    have ceiling_quotient_formula : 2 * N ≤ Θ ^ 452 := by
      have : 0 ≤ Θ ^ 451 := by positivity
      nlinarith
    have degree_formula_local_embedding_approximation : Θ ^ 452 ≤ T ^ (1 / 2000 : ℝ) := (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans h_theta_bound_4
    have unit_shift_lemma : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right (ceiling_quotient_formula.trans (degree_formula_local_embedding_approximation.trans unit_shift_lemma)) (inv_nonneg.mpr valuation_subring_integral.le)

theorem interval_shift_bounds {U t Θ : ℝ} (hΘ : 100 ≤ Θ) (ht : Θ ^ 9 ≤ t) (extension_defect : t / 8 ≤ U) (threshold_bound_indexing_construction : U ≤ t / 4) :
    t / 32 ≤ U ∧ U ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ ∧ U - 3 * Θ ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ - Θ ^ 6 ∧
      U - 3 * Θ - Θ ^ 6 ≤ t / 2 ∧ U ≤ t := by
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have bilinear_vanishing_main_implication : Θ ^ 9 = Θ ^ 8 * Θ := pow_succ _ _
  have z_sub_x_ne_zero : 100 * Θ ^ 8 ≤ Θ ^ 9 := by
    rw [bilinear_vanishing_main_implication]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 8]
  have ceiling_quotient_formula : Θ ≤ Θ ^ 8 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have bounded_isotropic_set_cardinality : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have drop_first_var_aeval : 0 ≤ Θ ^ 6 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem max_bound_with_coefficient_boost {D h T₁ Q C E n : ℝ} (hh : 0 ≤ h) (hT₁ : 0 ≤ T₁) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (homogeneous_approx_4 : D + h ≤ T₁ + C * h * Q * (E + n ^ 2)) :
    max D 0 + h ≤ T₁ + (C + 600) * h * Q * (E + n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have sym_alg_map_eq : 1 ≤ Q * (E + n ^ 2) := by nlinarith
  have k : h ≤ h * (Q * (E + n ^ 2)) := by nlinarith
  have drop_first_var_aeval : 0 ≤ C * (h * (Q * (E + n ^ 2))) := mul_nonneg hC (by nlinarith)
  have e1 : C * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) := by ring
  have e2 : (C + 600) * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) + 600 * (h * (Q * (E + n ^ 2))) := by
    ring
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD]; nlinarith
  · rw [max_eq_left hD]; nlinarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.theta_power_chain_bounds
