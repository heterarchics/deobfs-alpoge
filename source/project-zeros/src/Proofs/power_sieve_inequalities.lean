module
public import Proofs.nested_bound_construction
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.power_inequality_basics

open spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

theorem neg_pow_ineq_from_bound {x T s k : ℝ} {mk_renaming_perm : ℕ} (hT : x ^ mk_renaming_perm ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ mk_renaming_perm * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (pow_pos hx0 mk_renaming_perm) hT
  rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (rpow_exponent_bound hT hx hs hk)

theorem neg_pow_antitone {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem pow_add_rule {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.power_inequality_basics

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

open spectral_character_approximation.sieve_construction_estimates.main_existence_framework.power_inequality_basics

set_option maxHeartbeats 800000 in
theorem sieve_param_existence : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε ≤ 1 / 4) ∧
      (C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (C_times_plus_T_pow C A r N₀ κ h_witness_76 T o ε ≤ 1) ∧
      (10 * C_times_plus_T_pow C A r N₀ κ h_witness_76 T o ε + power_exponent_neg_one_third_pow_nine T ≤ galois_orbit_finiteness_2 * ε + x ^ (-(A₁ / 3))) ∧
      (10 * C_times_triple_nested_bound C A r N₀ κ h_witness_76 T o δ + power_exponent_neg_one_third_pow_nine T ≤ galois_orbit_finiteness_2 * δ + x ^ (-(A₁ / 3))) ∧
      (C * C_times_cubic_r3_sqrt_bound C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + power_exponent_neg_one_third_pow_nine T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|log_scale_factor C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro mk_renaming_perm h_aeval_eq_submodule B
  by_cases h_threshold_pos : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_4 h_threshold_pos⟩
  obtain ⟨combined_bounds_2, combined_bounds⟩ := construction_combined_bounds C cp ϑ A₁ a
  obtain ⟨h_log_dominated, h_log_poly_bound⟩ := log_poly_dominated_by_power (8 * C ^ 2) ϑ h_threshold_pos
  refine ⟨max (max combined_bounds_2 h_log_dominated) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param w
    T hh Y E ρ o ε U δ hw
  have hxa : combined_bounds_2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : h_log_dominated ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h_relaxation, obtain_tuple, destructured_tuple, w_obtained, h_construction_prop, h_main_bound_6, -, -, -, -, obtain_remaining_2, -, -, -, hnx, radius_bound_2, -, -, -, -⟩ :=
    combined_bounds x hxa η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param w
  obtain ⟨h_minkowski_approx, log_k_nonneg, -⟩ := h_log_poly_bound x hxb
  have hC : 1 ≤ C := h0.c_lower_bound_3
  have valuation_compat_3 : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.a1_lower_bound
  have hx1 : 1 ≤ x := h0.h_x_at_least_one
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg valuation_compat_3] at hxc
  have h_mono : C ≤ C ^ 2 := by nlinarith [mul_nonneg valuation_compat_3 (sub_nonneg.2 hC)]
  have c2_plus_3_le_c : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have c_cube_le_c_fourth : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg valuation_compat_3 3) (sub_nonneg.2 hC)]
  have c_pow_three_le_nine : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have map_alg_ne_zero : 0 ≤ C ^ 2 := sq_nonneg C
  have h_torsion_bound_2 : 0 ≤ C ^ 3 := pow_nonneg valuation_compat_3 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have imaginary_part_inequality : 0 ≤ max_a_four_plus_two a := by unfold max_a_four_plus_two; have := le_max_right a 4; linarith
  have h_in_annihilator : 0 ≤ log_scale_factor C A₁ a := by
    unfold log_scale_factor
    have : 0 ≤ 200 * C * max_a_four_plus_two a * (ceil_t_pow C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) valuation_compat_3) imaginary_part_inequality) (by positivity)
    linarith
  have h_bound_inequality : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|log_scale_factor C A₁ a| + |A₁| + 6) ≤ mk_renaming_perm :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h_aeval_eq_submodule)
  rw [abs_of_nonneg h_in_annihilator, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at h_bound_inequality
  have hT : x ^ mk_renaming_perm ≤ T := hw.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (pow_pos hx0 mk_renaming_perm) hT
  have hε0 : 0 ≤ ε := hw.epsilon_nonneg
  have h_delta_nonneg_3 : 0 ≤ δ := hw.delta_nonneg_2
  have h_o_nonneg : 0 ≤ o := hw.offset_nonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have zero_character_bounded_denominator : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_log_height_nonneg_2 : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_q_plus_one_bound : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      pow_add_rule hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_pow_ineq_10 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      pow_add_rule hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_x_le_shift : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right h_x_le_shift zero_character_bounded_denominator]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC zero_character_bounded_denominator]
  have fourier_parity : power_exponent_neg_one_third_pow_nine T ≤ q := by
    rw [hq]; unfold power_exponent_neg_one_third_pow_nine
    exact neg_pow_ineq_from_bound hT hx1 (by norm_num) (by norm_num; linarith)
  have h_c_le_k_cubed : 0 ≤ power_exponent_neg_one_third_pow_nine T := by unfold power_exponent_neg_one_third_pow_nine; exact (Real.rpow_pos_of_pos valuation_subring_integral _).le
  have ho : o ≤ x ^ (-(log_scale_factor C A₁ a + A₁ + 6)) :=
    le_trans hw.bound_20beta_times_pow (neg_pow_ineq_from_bound hT hx1 (by norm_num) (by linarith))
  have h_t_sq_ge_9 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    neg_pow_ineq_from_bound hT hx1 (by norm_num) (by linarith)
  have t_inv_span_singleton : T⁻¹ ≤ x ^ (-(log_scale_factor C A₁ a + A₁ + 4)) := by
    have := neg_pow_ineq_from_bound (s := 1) (k := log_scale_factor C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have h_le_coefficient : h_witness_76 ≤ x ^ log_scale_factor C A₁ a := destructured_tuple.trans (w_obtained.trans h_construction_prop)
  have hP1 : 1 ≤ x ^ log_scale_factor C A₁ a := Real.one_le_rpow hx1 h_in_annihilator
  have h_coefficient_bound_2 : (N₀ : ℝ) * κ ≤ x ^ log_scale_factor C A₁ a := by push_cast at h_main_bound_6; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ log_scale_factor C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ log_scale_factor C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ log_scale_factor C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ log_scale_factor C A₁ a := obtain_remaining_2.trans h_construction_prop
  have h_sqrt_nonneg_4 : 0 ≤ sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o := by
    unfold sqrt_N0_kappa_times_o_plus_T_pow
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_o_nonneg) (Real.rpow_pos_of_pos valuation_subring_integral _).le
  have o_is_pow_two : sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold sqrt_N0_kappa_times_o_plus_T_pow
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ log_scale_factor C A₁ a * x ^ (-(log_scale_factor C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho h_o_nonneg (by linarith)
    rw [pow_add_rule hx0 (show log_scale_factor C A₁ a + -(log_scale_factor C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have two_r_le_n : (2 : ℝ) * r ≤ n := by exact_mod_cast radius_bound_2
  have hr : (r : ℝ) ≤ x := by linarith
  have norm_inv_two_real_le_one : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      pow_add_rule hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have zero_in_ideal : 0 ≤ (r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o := mul_nonneg (sq_nonneg _) h_sqrt_nonneg_4
  have hO : (r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul norm_inv_two_real_le_one o_is_pow_two h_sqrt_nonneg_4 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.linear_expansion_of_A
  have x_leq_bound : x ≤ h_witness_76 := h_relaxation.trans obtain_tuple
  have h_min_spec : 0 ≤ h_witness_76 ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : h_witness_76 ^ (-A) ≤ q := by rw [hA, hq]; exact neg_pow_antitone hx0 x_leq_bound (by linarith)
  have h_witness_7 : T⁻¹ ≤ q :=
    t_inv_span_singleton.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have h_meet_step : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' t_inv_span_singleton (inv_nonneg.2 valuation_subring_integral.le) (by linarith)
    rw [pow_add_rule hx0 (show log_scale_factor C A₁ a + -(log_scale_factor C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have log_le_log_height : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := h_minkowski_approx.trans h0.h_threshold_8
  have h_log_nonneg_59 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_pow_bound : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have h_log_pow_nonneg : 0 ≤ Real.log x ^ 6 := pow_nonneg h_log_nonneg_59 6
  have h_eight_m_sq : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left h_log_pow_bound (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have h_house_sum_bound : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h_epsilon_bound_3 := hw.epsilon_upper_bound_one_over_hundred
    rw [Real.rpow_neg quadratic_form_real_part_nonnegativity, Real.rpow_two] at h_epsilon_bound_3
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_epsilon_bound_3 (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have c_plus_eps_pos : 64 * (C ^ 4 * ε) ≤ 1 := by
    have h_size_bound : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_eight_m_sq 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right h_size_bound hε0]
  have hCf : 10 * C ^ 3 ≤ galois_orbit_finiteness_2 := by
    rw [w.poly_degree_eq]; unfold polynomial_logarithmic_cost_expression
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.cp_pos).le
    have h2 : (0 : ℝ) ≤ (four_element_fin_vector C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε
      = C ^ 2 * ε + C * power_exponent_neg_one_third_pow_nine T + C * ((r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o) + h_witness_76 ^ (-A) := by
    unfold C_eps_plus_T_pow_plus_r2_term_plus_exp; ring
  have bilinear_form_action_on_e_j : C_times_plus_T_pow C A r N₀ κ h_witness_76 T o ε = C ^ 3 * ε + C ^ 2 * power_exponent_neg_one_third_pow_nine T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o) + C * h_witness_76 ^ (-A) + C * power_exponent_neg_one_third_pow_nine T := by
    unfold C_times_plus_T_pow C_eps_plus_T_pow_plus_r2_term_plus_exp; ring
  have h_sum_in_span : C_times_triple_nested_bound C A r N₀ κ h_witness_76 T o δ = C ^ 3 * δ + C ^ 2 * power_exponent_neg_one_third_pow_nine T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o) + C * h_witness_76 ^ (-A) + C * power_exponent_neg_one_third_pow_nine T := by
    unfold C_times_triple_nested_bound; ring
  have p1 := mul_le_mul_of_nonneg_left fourier_parity valuation_compat_3
  have p2 := mul_le_mul_of_nonneg_left hO valuation_compat_3
  have two_pow_le_ack_three := mul_le_mul_of_nonneg_left fourier_parity map_alg_ne_zero
  have pow_four_le_two_pow := mul_le_mul_of_nonneg_left hO map_alg_ne_zero
  have primrec2_const_second := mul_le_mul_of_nonneg_left hG valuation_compat_3
  have hecke_Hv_satisfies_condition := mul_le_mul_of_nonneg_right h_mono zero_character_bounded_denominator
  have prime_bound_2 := mul_le_mul_of_nonneg_right c2_plus_3_le_c zero_character_bounded_denominator
  have power_eight_le_two_pow := mul_le_mul_of_nonneg_right hC zero_character_bounded_denominator
  have lower_bound_9 := mul_le_mul_of_nonneg_right c_cube_le_c_fourth hε0
  have h_w_pos := mul_le_mul_of_nonneg_right (c2_plus_3_le_c.trans c_cube_le_c_fourth) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have intersection_preserves_invariants := mul_le_mul_of_nonneg_right hCf h_delta_nonneg_3
  have h_pp_nonneg := mul_le_mul_of_nonneg_right c_cube_le_c_fourth h_delta_nonneg_3
  have he0 : 0 ≤ C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε := by
    rw [heU]
    have := mul_nonneg map_alg_ne_zero hε0; have := mul_nonneg valuation_compat_3 h_c_le_k_cubed; have := mul_nonneg valuation_compat_3 zero_in_ideal
    linarith
  have heB : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have rank_subset_le : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_log_pow_le : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ h_log_nonneg_59 rank_subset_le 6
  have n_le_x_3 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have linear_le_tower : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.distance_between_paths_sharing_a_bit_at_most_four
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) linear_le_tower.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') linear_le_tower.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have scaled_bound_lower : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul n_le_x_3 h_log_pow_le h_log_pow_nonneg hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have h_j_bound_2 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left scaled_bound_lower zero_character_bounded_denominator)
      (mul_nonneg zero_character_bounded_denominator (mul_nonneg quadratic_form_real_part_nonnegativity h_log_pow_nonneg)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have unit_finsupp_bound : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have ceiling_quotient_formula : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 quadratic_form_real_part_nonnegativity)
    have degree_formula_local_embedding_approximation : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB quadratic_form_real_part_nonnegativity)
      positivity
    have unit_shift_lemma : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right h_house_sum_bound (by positivity)
    have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_right log_le_log_height quadratic_form_real_part_nonnegativity
    have pair_five_eq_inv := mul_le_mul_of_nonneg_right h_j_bound_2 (sq_nonneg (n : ℝ))
    have bounded_isotropic_set_cardinality : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have moller_column_decomposition : C * C_times_cubic_r3_sqrt_bound C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + power_exponent_neg_one_third_pow_nine T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o)
        + 2 * (C ^ 2 * power_exponent_neg_one_third_pow_nine T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + power_exponent_neg_one_third_pow_nine T := by
    unfold C_times_cubic_r3_sqrt_bound; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.n_le_two_en; linarith
  have h_cubic_identity_2 : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have h_x_le_qx : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_poly_ineq_5 : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have boolean_component_weight : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_cubic_identity_2 hs0) h_torsion_bound_2
  have double_poly_map := mul_le_mul_of_nonneg_left h_x_le_qx h_torsion_bound_2
  have implication_chain_3 := mul_le_mul_of_nonneg_left boolean_component_weight h_log_height_nonneg_2
  have q_bracket_bound := mul_le_mul_of_nonneg_left hO h_torsion_bound_2
  have ev_negation_identity := mul_le_mul_of_nonneg_left h_witness_7 h_torsion_bound_2
  have four_arg_typed_product := mul_le_mul_of_nonneg_left h_meet_step h_torsion_bound_2
  refine ⟨?_, unit_finsupp_bound, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [bilinear_form_action_on_e_j]; linarith
  · rw [bilinear_form_action_on_e_j]; linarith
  · rw [h_sum_in_span]; linarith
  · rw [moller_column_decomposition, hs]; linarith

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
