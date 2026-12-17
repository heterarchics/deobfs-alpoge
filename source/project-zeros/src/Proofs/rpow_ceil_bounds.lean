module
public import Proofs.nested_bound_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

namespace rpow_ceil_construction_bounds

theorem rpow_mul_nat {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem rpow_mul_bound {x A B p q : ℝ} (hx : 1 ≤ x) (h_poly_coeff_nonneg : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans h_poly_coeff_nonneg hA)

theorem mul_rpow_le_rpow_succ {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem nat_ceil_le_two_mul_rpow_ceil_construction_bounds {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem nat_ceil_pos_ge_one {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem nat_ceil_rpow_le_rpow_succ {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (nat_ceil_le_two_mul_rpow_ceil_construction_bounds (Real.one_le_rpow (by linarith) hp)) (mul_rpow_le_rpow_succ (by linarith) hx)

end rpow_ceil_construction_bounds

open rpow_ceil_construction_bounds

theorem log_poly_dominated_by_power : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ h_threshold_pos
  have reduction_coordinate_height_dichotomy := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) h_threshold_pos
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at reduction_coordinate_height_dichotomy h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have nonzero_weight_existence_main_implication_chains_2 := reduction_coordinate_height_dichotomy.bound hc
  have eval_rename_sum_inr_eq_aeval_map := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((nonzero_weight_existence_main_implication_chains_2.and eval_rename_sum_inr_eq_aeval_map).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨poly_struct_invariance, card_le_two_pow_T⟩, bL⟩, choice_2_aI1_n1_le_k0_2T⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg choice_2_aI1_n1_le_k0_2T
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at poly_struct_invariance
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at card_le_two_pow_T
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w boolean_component_weight hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) boolean_component_weight
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) poly_struct_invariance, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) card_le_two_pow_T
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem rpow_exponent_bound {x T s k : ℝ} {mk_renaming_perm : ℕ} (hT : x ^ mk_renaming_perm ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ mk_renaming_perm * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((mk_renaming_perm : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ mk_renaming_perm) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace rpow_ceil_construction_bounds

theorem base_threshold_constant {C A₁ u k : ℝ} (spectrum_map_comp : 1 ≤ C) (hA : 20 ≤ A₁) (find_greatest_le_six : 6 ≤ u) (h_det_ne_zero_3 : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have h_seven_one_le_k : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have transition_matrix_existence : 0 ≤ k := by linarith
  have transfer_prop_a : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right h_seven_one_le_k transition_matrix_existence
  have k_at_least_three : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right h_seven_one_le_k (sq_nonneg k)
  have two_k_le_38kq : 0 ≤ k ^ 3 := pow_nonneg transition_matrix_existence 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left h_det_ne_zero_3 hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right find_greatest_le_six (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have pow_le_t_2 : 0 ≤ u * k := mul_nonneg hu0 transition_matrix_existence
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) pow_le_t_2
  have hP : 0 ≤ u * k * k := mul_nonneg pow_le_t_2 transition_matrix_existence
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 two_k_le_38kq
  have reduction_coordinate_height_dichotomy : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right spectrum_map_comp h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have z_sub_x_ne_zero : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have h_sub_ne_zero : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right find_greatest_le_six two_k_le_38kq
  have eval_sum_result : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) spectrum_map_comp zero_le_one hP
    linarith
  have hd_one_one : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have valuation_compat_3 : 0 ≤ u * k * k * C := by linarith
  have h_nonneg_product2 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, h_nonneg_product2, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side)
    (h_pad_property : r = ⌊cp * m / 2⌋₊) (h_x_lower_bound_2 : 1000 ≤ x) (log_k_nonneg : 2 * ((four_element_fin_vector C : ℝ) + 7) + 2 ≤ Real.log x)
    (house_pow_le_pow_house : (2 * ((four_element_fin_vector C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((four_element_fin_vector C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_c_sq_bound : (0 : ℝ) ≤ four_element_fin_vector C := Nat.cast_nonneg _
  have l_ne_one : 1 ≤ Real.log x := by linarith
  have linear_le_tower : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul l_ne_one l_ne_one zero_le_one (by linarith)
  have h_witness_37 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_log_bound_159 : 1 ≤ Real.log x ^ 3 := by linarith
  have zero_character_bounded_denominator : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have integral_valued_implies_bounded_denominator : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg zero_character_bounded_denominator (by linarith)
  have h_two_q_le_exp : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((four_element_fin_vector C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have norm_inv_two_rat_le_one : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left h_log_bound_159 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.h_threshold_8
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.cp_pos hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.m_leq_D_n
  have h_cp_le_one : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [h_pad_property]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.cp_pos.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [h_pad_property]; exact Nat.lt_floor_add_one _
  have h_cp_n_le_m : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right h_cp_le_one (Nat.cast_nonneg m)
  have radius_bound_2 : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.n_le_two_en], by exact_mod_cast radius_bound_2, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.n_le_two_en]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.distance_between_paths_sharing_a_bit_at_most_four]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((four_element_fin_vector C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.log_cubed_le_side]
  · rw [div_le_div_iff₀ (by positivity) H.cp_pos]
    linarith [mul_le_mul_of_nonneg_right hm1 H.cp_pos.le, hr']

set_option maxHeartbeats 800000 in
theorem at_power {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {hp_decomp h_witness_76 subgroup_exists real_param : ℝ} (spectrum_map_comp : 1 ≤ C) (hA : 20 ≤ A₁)
    (h_x_lower_bound_2 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = power_25_ceil a x)
    (hκ : κ = f_i A₁ x) (hN' : N' = scaled_power_ceil C A₁ a x) (big_ineq_result : N'' = composite_ceil C A₁ a x) (h_one_le_norm : hp_decomp = power_with_clamped_exponent a x)
    (h_g_prop : h_witness_76 = iterated_power_one C A₁ a x) (h_existence : subgroup_exists = iterated_power_two C A₁ a x) (h_iterated_power_three : real_param = iterated_power_three C A₁ a x) :
    x ≤ hp_decomp ∧ hp_decomp ≤ h_witness_76 ∧ h_witness_76 ≤ subgroup_exists ∧ subgroup_exists ≤ real_param ∧ real_param ≤ x ^ log_scale_factor C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_witness_76 ∧
      subgroup_exists ^ C ≤ real_param ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ real_param ∧ (N'' : ℝ) ≤ x ^ log_scale_factor C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ real_param := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, u_expression⟩ : ∃ u, max_a_four_plus_two a = u := ⟨_, rfl⟩
  obtain ⟨k, h_ceil_t_pow_eq⟩ : ∃ k : ℝ, (ceil_t_pow C A₁ : ℝ) = k := ⟨_, rfl⟩
  have find_greatest_le_six : 6 ≤ u := by rw [← u_expression]; unfold max_a_four_plus_two; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← u_expression]; unfold max_a_four_plus_two; linarith [le_max_left a 4]
  have h_det_ne_zero_3 : C + 2 * A₁ + 30 ≤ k := by
    rw [← h_ceil_t_pow_eq]; unfold ceil_t_pow; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨modular_form_fourier_parity, E2, lie_adjugation_intertwining, weight_decomposition_proximity, valuation_integrality_spectral, E6, E7, E8, bilinear_vanishing_from_condition, congr_fun_eval, c_coeff_bound, hP0, h_nonneg_product2, h_e_eq_zero⟩ := base_threshold_constant spectrum_map_comp hA find_greatest_le_six h_det_ne_zero_3
  have h_in_annihilator : log_scale_factor C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold log_scale_factor; rw [u_expression, h_ceil_t_pow_eq]
  have e1 : hp_decomp = x ^ u := by rw [h_one_le_norm, ← u_expression]; rfl
  have e2 : h_witness_76 = x ^ (u * k) := by
    rw [h_g_prop]; unfold iterated_power_one power_with_clamped_exponent; rw [rpow_mul_nat hx0.le, u_expression, h_ceil_t_pow_eq]
  have eval_rename_sum_inr_eq_aeval_map : subgroup_exists = x ^ (u * k * k) := by
    rw [h_existence]; unfold iterated_power_two iterated_power_one power_with_clamped_exponent; rw [rpow_mul_nat hx0.le, rpow_mul_nat hx0.le, u_expression, h_ceil_t_pow_eq]
  have bounded_rational_projection_from_linear_map : real_param = x ^ (u * k * k * (30 * k)) := by
    rw [h_iterated_power_three]; unfold iterated_power_three iterated_power_two iterated_power_one power_with_clamped_exponent
    rw [rpow_mul_nat hx0.le, rpow_mul_nat hx0.le, rpow_mul_nat hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, u_expression, h_ceil_t_pow_eq]
  have h_n0_ceil : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold power_25_ceil power_with_clamped_exponent; rw [rpow_mul_nat hx0.le]; simp only [Nat.cast_ofNat, u_expression]
  have matrix_property_2 : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold f_i; rw [Real.rpow_neg hx0.le, inv_inv, rpow_mul_nat hx0.le]
    simp only [Nat.cast_ofNat]
  have n_prime_def : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold scaled_power_ceil iterated_power_two iterated_power_one power_with_clamped_exponent
    rw [rpow_mul_nat hx0.le, rpow_mul_nat hx0.le, ← Real.rpow_mul hx0.le, u_expression, h_ceil_t_pow_eq]
  have n_double_prime_eq_ceil : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [big_ineq_result]; unfold composite_ceil
    rw [← hN', ← h_existence, ← h_iterated_power_three, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have n0_le_rpow : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [h_n0_ceil]; exact nat_ceil_rpow_le_rpow_succ hx2 (by linarith)
  have kappa_algebra_map_eq : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [matrix_property_2]; exact nat_ceil_rpow_le_rpow_succ hx2 (by linarith)
  have h_n_prime_le : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [n_prime_def]; exact nat_ceil_rpow_le_rpow_succ hx2 h_nonneg_product2
  have h_poly_coeff_nonneg := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have h_nonneg_35 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg h_poly_coeff_nonneg.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 modular_form_fourier_parity
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, eval_rename_sum_inr_eq_aeval_map]; exact mono hx1 lie_adjugation_intertwining
  · rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]; exact mono hx1 weight_decomposition_proximity
  · rw [bounded_rational_projection_from_linear_map, h_in_annihilator]; exact mono hx1 valuation_integrality_spectral
  · push_cast; rw [e2]
    exact le_trans (rpow_mul_bound hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) n0_le_rpow kappa_algebra_map_eq) (mono hx1 E6)
  · rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [matrix_property_2]; exact nat_ceil_pos_ge_one (Real.rpow_pos_of_pos hx0 _)
  · rw [n_prime_def]; exact nat_ceil_pos_ge_one (Real.rpow_pos_of_pos hx0 _)
  · rw [n_double_prime_eq_ceil]; exact nat_ceil_pos_ge_one (pow_pos (by linarith) 2)
  · rw [bounded_rational_projection_from_linear_map]; exact le_trans h_n_prime_le (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (rpow_mul_bound hx1 h_poly_coeff_nonneg.le (Nat.cast_nonneg _) le_rfl h_n_prime_le) (mono hx1 bilinear_vanishing_from_condition)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have w_pair : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, rpow_mul_nat hx0.le]; norm_num
    have fourier_parity : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 h_e_eq_zero
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have h_q_pow_le_t := mul_rpow_le_rpow_succ (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [n_double_prime_eq_ceil, h_in_annihilator]
    exact le_trans (by linarith) (le_trans h_q_pow_le_t (mono hx1 congr_fun_eval))
  · push_cast
    rw [bounded_rational_projection_from_linear_map]
    have h_lo : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := rpow_mul_bound hx1 (Nat.cast_nonneg _) (by positivity) h_lo hr1
    have s2 := rpow_mul_bound hx1 (by positivity) (Nat.cast_nonneg _) s1 n0_le_rpow
    have main_theorem_chain_2_main_implication_chains := rpow_mul_bound hx1 (by positivity) (Nat.cast_nonneg _) s2 kappa_algebra_map_eq
    have main_theorem_chain_3_main_implication_chains := rpow_mul_bound hx1 (by positivity) (Nat.cast_nonneg _) main_theorem_chain_2_main_implication_chains h_n_prime_le
    have hypotheses_implication_chain := rpow_mul_bound hx1 (by positivity) (by positivity) main_theorem_chain_3_main_implication_chains hr1
    exact le_trans hypotheses_implication_chain (mono hx1 c_coeff_bound)

end rpow_ceil_construction_bounds

theorem construction_combined_bounds : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
      x ≤ hp_decomp ∧ hp_decomp ≤ h_witness_76 ∧ h_witness_76 ≤ subgroup_exists ∧ subgroup_exists ≤ real_param ∧ real_param ≤ x ^ log_scale_factor C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_witness_76 ∧
      subgroup_exists ^ C ≤ real_param ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ real_param ∧ (N'' : ℝ) ≤ x ^ log_scale_factor C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ real_param ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((four_element_fin_vector C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨shifted_weierstrass_p_weierstrass_curve_parametrization, hxL⟩ := log_poly_dominated_by_power (2 * ((four_element_fin_vector C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) shifted_weierstrass_p_weierstrass_curve_parametrization), ?_⟩
  intro x hx η n m L side H galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param W
  have h_x_lower_bound_2 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have gap_expression : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_lower_bound_4 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, log_k_nonneg, house_pow_le_pow_house⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨rpow_ceil_val, main_hypothesis_set_3_holds, h_bound_8, h_bound_result_6, gl_int_to_matrix_R⟩ := rpow_ceil_construction_bounds.small H W.r_eq h_x_lower_bound_2 log_k_nonneg house_pow_le_pow_house
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_bound_8
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, h_renaming_exists_2, exists_renaming_subgroup_2, decomposition_result_2, h_witness_74, h_21, witness_component, h_tuple_component_3, last_property, h_last_witness, h_last_cond_2, h_decomp_9, hermitian_power_series⟩ :=
    rpow_ceil_construction_bounds.at_power H.c_lower_bound_3 H.a1_lower_bound h_x_lower_bound_2 H.pointwise_bound hrx W.n_zero_product W.kappa_threshold W.poly_g_bound W.n_double_prime W.clamped_exp_eq W.eq_iter
      W.iterated_power_eq W.eq_5_x
  exact ⟨g1, h_renaming_exists_2, exists_renaming_subgroup_2, decomposition_result_2, h_witness_74, h_21, witness_component, h_tuple_component_3, last_property, h_last_witness, h_last_cond_2, h_decomp_9, hermitian_power_series, rpow_ceil_val, main_hypothesis_set_3_holds, h_bound_8, h_bound_result_6,
    gl_int_to_matrix_R, gap_expression, h_lower_bound_4⟩

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
