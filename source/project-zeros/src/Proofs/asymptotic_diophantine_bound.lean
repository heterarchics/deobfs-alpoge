module
public import Proofs.log_poly_growth_bounds

@[expose] public section

noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.asymptotic_diophantine_bound_2

theorem asymptotic_diophantine_bound (CP ϑ auxiliary_degree_bound_local_embedding_approximation A' h₀ B : ℝ) (cG cS box_theta_transform : ℕ) (h_threshold_pos : 0 < ϑ) (intertwining_structured_decomposition_partition_2 : 12 ≤ auxiliary_degree_bound_local_embedding_approximation) (hh₀ : 2 * A' + 60 ≤ h₀)
    (mat_vec_eq_delta : 1000 * (⌈A'⌉₊ + ⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ + cG + cS + 20) ≤ box_theta_transform) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ box_theta_transform ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ auxiliary_degree_bound_local_embedding_approximation * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ auxiliary_degree_bound_local_embedding_approximation ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨prime_ideal_divisibility_tools, h5⟩ := log_power_growth_bounds.log_pow_le_x_pow_exists_threshold ϑ h_threshold_pos 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨ideal_map_homogeneous_saturation, reduction_coordinate_height_dichotomy⟩ := log_power_growth_bounds.log_pow_le_x_pow_exists_threshold ϑ h_threshold_pos 3 (2 / Real.log 2) 0
  obtain ⟨field_extension_ideal_transfer, h7⟩ := log_power_growth_bounds.log_pow_le_x_pow_exists_threshold ϑ h_threshold_pos 1 (max CP 0) 1
  obtain ⟨span_generation_transfer, z_sub_x_ne_zero⟩ := log_power_growth_bounds.log_pow_le_x_pow_exists_threshold ϑ h_threshold_pos 1 |B| 0
  obtain ⟨valuation_evaluation_lemmas, h_sub_ne_zero⟩ := log_power_growth_bounds.log_pow_le_x_pow_exists_threshold ϑ h_threshold_pos 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨h_poly_dominated, h13⟩ := log_power_growth_bounds.log_poly_dominated_by_linear 3 1 0
  obtain ⟨h_poly_dominated_2, one_minus_s_sq⟩ := log_power_growth_bounds.log_poly_dominated_by_linear 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max prime_ideal_divisibility_tools ideal_map_homogeneous_saturation)) (max (max field_extension_ideal_transfer span_generation_transfer) (max valuation_evaluation_lemmas (max h_poly_dominated h_poly_dominated_2))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_size_bound, hex⟩, prime_ideal_div_tools, n_le_iterate⟩, ⟨field_extension_transfer, n_def_eq⟩, iterate_g_le_mono, h_witness_component, h_v_pow_val⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have rank_subset_le : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h_threshold_pos.le).trans hxn
  have h_dioph_approx_cond : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have choice_cubic_bound : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x prime_ideal_div_tools
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have divides_power_of_two : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := reduction_coordinate_height_dichotomy x n_le_iterate
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have k_times_bounded_by_power_of_two : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x field_extension_transfer; rw [pow_one] at this; linarith
  have choice_triple_product_bound_choice_cardinality_bounds_3 : |B| * Real.log x ≤ n := by
    have := z_sub_x_ne_zero x n_def_eq; rw [pow_one] at this; linarith
  have gamma_two_lower_bound_one : (cG : ℝ) + cS + 2 ≤ n := by
    have := h_sub_ne_zero x iterate_g_le_mono
    simp only [zero_mul, zero_add] at this
    linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have box_theta_bound : (1000 : ℝ) * (⌈A'⌉₊ + ⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ + cG + cS + 20) ≤ box_theta_transform := by exact_mod_cast mat_vec_eq_delta
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : auxiliary_degree_bound_local_embedding_approximation ≤ (⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ : ℝ) := Nat.le_ceil auxiliary_degree_bound_local_embedding_approximation
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have h_min_spec : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_ceil_bound_16 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ box_theta_transform := by linarith
  have h_degree_bound_40 : auxiliary_degree_bound_local_embedding_approximation + 20 ≤ (box_theta_transform : ℝ) * (1 / 1000) := by linarith
  have h_prod_ne_zero : x ≤ T := (le_self_pow₀ hx1 (by omega : box_theta_transform ≠ 0)).trans hT
  have analytic_approx : 1 ≤ T := by linarith
  have choice_complex_inequality : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have y2_lower_bound_by_one : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg valuation_subring_integral.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have pade_approx_main : Real.log x ^ 3 ≤ x := by have := h13 x h_witness_component; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have card_combined_type_le_y2 : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have h_last_bound_3 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) pade_approx_main h_last_bound_3 (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have pow_le_pow_y : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have choice_y2_power_bound : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := one_minus_s_sq (T ^ (1 / 1000 : ℝ)) (h_v_pow_val.trans hyx)
    rw [pow_one, Real.log_rpow valuation_subring_integral] at h1
    linarith
  have squared_norm_bound_3 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ quadratic_form_real_part_nonnegativity h_dioph_approx_cond _
  have one_le_pow_eighteen : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have norm_nonneg_z : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have choice_sigma3_bound : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) norm_nonneg_z
    linarith
  have choice_combined_upper_bound : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have choice_structural_property : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      log_power_growth_bounds.nat_pow_le_real_pow_of_exponent_bound (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ auxiliary_degree_bound_local_embedding_approximation := Real.rpow_nonneg hx0.le _
  have choice_final_inequality : x ^ auxiliary_degree_bound_local_embedding_approximation * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity h_dioph_approx_cond 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have ackermann_bound_by_A : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have h_exp_identity : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ auxiliary_degree_bound_local_embedding_approximation * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ auxiliary_degree_bound_local_embedding_approximation * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ auxiliary_degree_bound_local_embedding_approximation * x ^ 15 := mul_le_mul_of_nonneg_left ackermann_bound_by_A hxa
      _ = x ^ (auxiliary_degree_bound_local_embedding_approximation + 15) := by rw [Real.rpow_add hx0, h_exp_identity]
      _ ≤ T ^ (1 / 1000 : ℝ) := log_power_growth_bounds.pow_le_pow_of_exponent_bound hx1 hT (by norm_num) (by linarith)
  have bound_on_scaled_n2 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ auxiliary_degree_bound_local_embedding_approximation := by
    have h_off_diag_zero_2 : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := squared_norm_bound_3
      _ = x ^ (12 : ℝ) := h_off_diag_zero_2.symm
      _ ≤ x ^ auxiliary_degree_bound_local_embedding_approximation := Real.rpow_le_rpow_of_exponent_le hx1 intertwining_structured_decomposition_partition_2
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have rpow_neg_one_2 : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have bound_sum_below_lambda : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg valuation_subring_integral.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_neg_one T]; norm_num
    have choice_2_aI1_n1_le_k0_2T : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      log_power_growth_bounds.neg_pow_ineq_from_bound hx1 hT (by norm_num) (by linarith)
    have choice_a_n1_bound : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      log_power_growth_bounds.neg_pow_ineq_from_bound hx1 hT (by norm_num) (by linarith)
    rw [rpow_neg_one_2] at choice_2_aI1_n1_le_k0_2T choice_a_n1_bound
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left choice_2_aI1_n1_le_k0_2T hw
    have c2 := mul_le_mul_of_nonneg_left choice_a_n1_bound hw
    have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, rank_subset_le, hn1, h_dioph_approx_cond, choice_cubic_bound, divides_power_of_two, k_times_bounded_by_power_of_two, choice_triple_product_bound_choice_cardinality_bounds_3, gamma_two_lower_bound_one, valuation_subring_integral, choice_complex_inequality, y2_lower_bound_by_one, card_combined_type_le_y2, choice_y2_power_bound, choice_sigma3_bound, choice_combined_upper_bound, choice_structural_property, choice_final_inequality, bound_on_scaled_n2, bound_sum_below_lambda, ?_⟩
  intro η hη h_nonvanishing_11
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, rpow_neg_one_2]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    log_power_growth_bounds.neg_pow_ineq_from_bound hx1 hT (by positivity) (by norm_num; linarith)
  have eta2_over_eta3_cubed : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt h_nonvanishing_11
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have b_pos_x : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg valuation_subring_integral.le _) (Real.rpow_nonneg valuation_subring_integral.le _)) (Real.sqrt_nonneg _)
  have power_ineq : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ quadratic_form_real_part_nonnegativity h_dioph_approx_cond _
  have h_sc_reaches : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul power_ineq (by linarith) b_pos_x (pow_nonneg hx0.le _)
  have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end spectral_character_approximation.sieve_bootstrap_existence.asymptotic_diophantine_bound_2
