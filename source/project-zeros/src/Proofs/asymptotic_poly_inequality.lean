module
public import Proofs.nested_bound_construction
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

namespace numeric_polynomial_inequalities

theorem core_construction (h T M x N' N'' P Q m e e2 eigenvalue_condition_pullback homogeneous_valuation_norm_bounds theta_shifted_by_characteristic choice_q_H_pi_bound : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (v_le_bound_expr : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (h_continuous_3 : theta_shifted_by_characteristic ≤ h) (hN' : N' ≤ M) (nat_between_bounds : 0 ≤ N')
    (big_ineq_result : N'' ≤ M) (h_npp_nonneg : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (h_log_height_nonneg_2 : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (e2_intertwining : e2 ≤ x) (h_e2_nonneg : 0 ≤ e2)
    (hl : 0 ≤ choice_q_H_pi_bound) (l_ne_one : choice_q_H_pi_bound ≤ 1) (h_r_bound_le_qy : eigenvalue_condition_pullback ≤ 5 * x ^ 5) (h_bound_plus_kappa : homogeneous_valuation_norm_bounds ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * choice_q_H_pi_bound) + h * P * eigenvalue_condition_pullback + theta_shifted_by_characteristic) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * choice_q_H_pi_bound) + h * Q * homogeneous_valuation_norm_bounds ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * choice_q_H_pi_bound) + h * Q * homogeneous_valuation_norm_bounds + theta_shifted_by_characteristic)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have h_one_le_mx6 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have h_one_le_bound : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have h_one_le_m_sq_x_pow7 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := h_one_le_m_sq_x_pow7.trans v_le_bound_expr
  have x_sq_le_x_pow6 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have pow_le_pow_10 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have h_le_maximal : 0 ≤ h * M := mul_nonneg hh M0
  have power_bound_9 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one h_one_le_bound)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := v_le_bound_expr
  have h_w_nonneg_2 : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one h_one_le_bound)
  have h_ne_zero_2 : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left power_bound_9 hh
  have h_mul_in_ideal : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have h_indep_family_2 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * choice_q_H_pi_bound ≤ x := (mul_le_of_le_one_right he0 l_ne_one).trans he
  have block_matrix_zero_identity : 0 ≤ e * choice_q_H_pi_bound := mul_nonneg he0 hl
  have h_log_product_bound_2 : e2 * choice_q_H_pi_bound ≤ x := (mul_le_of_le_one_right h_e2_nonneg l_ne_one).trans e2_intertwining
  have h_nonneg_prod_4 : 0 ≤ e2 * choice_q_H_pi_bound := mul_nonneg h_e2_nonneg hl
  have h_mellin_bound : m * (e * choice_q_H_pi_bound) ≤ x * x := mul_le_mul hm el block_matrix_zero_identity x0
  have h_m_mul_bound : m * (e2 * choice_q_H_pi_bound) ≤ x * x := mul_le_mul hm h_log_product_bound_2 h_nonneg_prod_4 x0
  have i_two_ge_one : h * P * m * (e * choice_q_H_pi_bound) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * choice_q_H_pi_bound) = (h * P) * (m * (e * choice_q_H_pi_bound)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) h_mellin_bound (mul_nonneg hm0 block_matrix_zero_identity) h_le_maximal
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left x_sq_le_x_pow6 h_le_maximal
      _ = h * (M * x ^ 6) := by ring
  have alpha_plus_three_le_two_pow_i_two : h * P * eigenvalue_condition_pullback ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * eigenvalue_condition_pullback ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left h_r_bound_le_qy (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) h_le_maximal
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have index_type_d_lower_bound_one : theta_shifted_by_characteristic ≤ h * (M * x ^ 6) := h_continuous_3.trans (le_mul_of_one_le_right hh h_one_le_mx6)
  have hI : h * P * m * (e * choice_q_H_pi_bound) + h * P * eigenvalue_condition_pullback + theta_shifted_by_characteristic ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one h_one_le_mx6); linarith
  have aeval_ring_hom_transcendence_composite_result : h * Q * m * (e2 * choice_q_H_pi_bound) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * choice_q_H_pi_bound) = (h * Q) * (m * (e2 * choice_q_H_pi_bound)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) h_m_mul_bound (mul_nonneg  hm0 h_nonneg_prod_4) h_le_maximal
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left x_sq_le_x_pow6 h_le_maximal
      _ = h * (M * x ^ 6) := by ring
  have j_cusp_form_discriminant_decay : h * Q * homogeneous_valuation_norm_bounds ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * homogeneous_valuation_norm_bounds ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left h_bound_plus_kappa (mul_nonneg hh h_log_height_nonneg_2)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * choice_q_H_pi_bound) + h * P * eigenvalue_condition_pullback + theta_shifted_by_characteristic) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI nat_between_bounds
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have left_kernel_of_one_minus_eps : 10 * (h * Q * m * (e2 * choice_q_H_pi_bound) + h * Q * homogeneous_valuation_norm_bounds + theta_shifted_by_characteristic) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * choice_q_H_pi_bound) + h * Q * homogeneous_valuation_norm_bounds + theta_shifted_by_characteristic)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps h_npp_nonneg
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right big_ineq_result (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end numeric_polynomial_inequalities

theorem asymptotic_polynomial_bound_construction_threshold_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * C_times_X_plus_n2 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := construction_combined_bounds C cp ϑ A₁ a
  refine ⟨max c ⌈2 * log_scale_factor C A₁ a + 7⌉₊, ?_⟩
  intro mk_renaming_perm h_aeval_eq_submodule B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, theta_pow_four_pos, -, -, -, h_natural_bound, h_obtain_result_3, h_remaining_property, h_prop_5, h_eval_monic_zero, depth_bound_hypothesis, h_bound_53, -, -, h_m_le_n_3, hc_quotient, h_last_component_22⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      hp_decomp h_witness_76 subgroup_exists real_param hw
  have h_eigenvector_exists : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) h_eigenvector_exists
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have valuation_compat_3 : (0 : ℝ) ≤ C := le_trans zero_le_one h0.c_lower_bound_3
  have hp0 : 0 ≤ log_scale_factor C A₁ a := by
    unfold log_scale_factor max_a_four_plus_two
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (ceil_t_pow C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) valuation_compat_3) h1) h3
    linarith [h0.a1_lower_bound]
  have hM1 : 1 ≤ x ^ log_scale_factor C A₁ a := Real.one_le_rpow x1 hp0
  have analytic_approx : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.sc_T_lower_bound
  have h_continuous_3 : T ^ c ≤ h := (pow_le_pow_right₀ analytic_approx (le_of_max_le_left h_aeval_eq_submodule)).trans hW.t_pow_le_h
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one analytic_approx) c) h_continuous_3
  have v_le_bound_expr : (x ^ log_scale_factor C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * log_scale_factor C A₁ a + 7) = (x ^ log_scale_factor C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * log_scale_factor C A₁ a + 7 = log_scale_factor C A₁ a + log_scale_factor C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * log_scale_factor C A₁ a + 7) ≤ x ^ ((⌈2 * log_scale_factor C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have bounded_rational_projection_from_linear_map : x ^ ⌈2 * log_scale_factor C A₁ a + 7⌉₊ ≤ x ^ mk_renaming_perm := pow_le_pow_right₀ x1 (le_of_max_le_right h_aeval_eq_submodule)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (bounded_rational_projection_from_linear_map.trans hW.sc_T_lower_bound)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.h_threshold_8
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have h_deriv_on_ratfunc : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.m_leq_D_n
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have h_log_nonneg_29 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.eq_two_def]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have h_last_bound_3 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l_ne_one : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.epsilon_nonneg
  have epsilon_minus_one_mem : ε ≤ 1 := hW.epsilon_upper_bound_one_over_hundred.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have C3_mul_n_plus_log2T_sq_le_kt : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have cramer_rule_det : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_m_le_n_3 valuation_compat_3
        _ = 4 * C / cp := by ring
        _ ≤ x := h_last_component_22
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul epsilon_minus_one_mem hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have group_action_jet_smoothness : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) l_ne_one).trans depth_bound_hypothesis
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h_last_bound_3) group_action_jet_smoothness 2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have symplectic_action_implies_matrix_en : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.E_le_of_singletons_le.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have h_one_le_cube : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have corollary_Q : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.h_energy_nonneg; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul cramer_rule_det hb corollary_Q x0.le
      _ = 4 * x ^ 4 := by ring
  have h_n_plus_one_x_lt_one : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → C_times_X_plus_n2 C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ one_point_weighted_sum_probabilistic_independence_bounds
    unfold C_times_X_plus_n2
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) valuation_compat_3
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right hc_quotient (add_nonneg one_point_weighted_sum_probabilistic_independence_bounds (sq_nonneg x))
  have h_r_bound_le_qy : C_times_X_plus_n2 C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := h_n_plus_one_x_lt_one _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have h_bound_plus_kappa : C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := h_n_plus_one_x_lt_one _ _ h_r_bound_le_qy (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ log_scale_factor C A₁ a := by
    have := h_eval_monic_zero.trans theta_pow_four_pos; push_cast at this; exact this
  have h_n_prime_ge_one : (1 : ℝ) ≤ N' := by exact_mod_cast h_natural_bound
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ log_scale_factor C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 h_n_prime_ge_one
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ log_scale_factor C A₁ a := hPN
  exact numeric_polynomial_inequalities.core_construction h T (x ^ log_scale_factor C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) h_eigenvector_exists hM1 v_le_bound_expr hh
    h_continuous_3 (h_remaining_property.trans theta_pow_four_pos) (Nat.cast_nonneg _) h_prop_5 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) h_deriv_on_ratfunc
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) h_log_nonneg_29 (Nat.cast_nonneg _) h_last_bound_3 l_ne_one h_r_bound_le_qy h_bound_plus_kappa

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

