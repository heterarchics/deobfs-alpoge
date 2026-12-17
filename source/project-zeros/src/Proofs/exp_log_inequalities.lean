module
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds.exp_log_power_identities

theorem pow_two_as_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem k_plus_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem pow_bound_exp {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem log_bound_exp {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem eta_le_s_neg_three {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds.exp_log_power_identities

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

set_option maxHeartbeats 800000 in
open exp_log_power_identities in
theorem existence_of_side_bound : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun mk_renaming_perm h_aeval_eq_submodule B => ?_⟩
  by_cases h_threshold_pos : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_4 h_threshold_pos⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := log_poly_dominated_by_power (D + 2 * K' + 4) ϑ h_threshold_pos
  obtain ⟨x₃, hx₃⟩ := construction_combined_bounds C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨block_decomp_2, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, radius_bound_2, h_c_sq_bound, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param W
  have hx1 : 1 ≤ x := h0.h_x_at_least_one
  have hx0 : 0 < x := by linarith
  have spectrum_map_comp : 1 ≤ C := h0.c_lower_bound_3
  have hA₁ : 20 ≤ A₁ := h0.a1_lower_bound
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h_one_le_k_2 : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have l_ne_one : 1 ≤ Real.log x := by linarith
  have h_last_bound_3 : 0 < Real.log x := by linarith
  have h_log_two_nonneg : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_log_two_gt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_two_nonneg_2 : 0 < Real.log 2 := by linarith
  have h_x_pow_eq : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 h_threshold_pos.le
  have hn : x ^ ϑ ≤ n := h0.h_threshold_8
  have hn1 : (1 : ℝ) ≤ n := h_x_pow_eq.trans hn
  have is_min_on_point : K' * Real.log x ≤ n * Real.log 2 := by
    have h_log_bound_91 : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ l_ne_one (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left h_log_bound_91 (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h_r_bound_le_qy : 1 ≤ Y := hW.h_y_bound
  have log_height_nonneg : 0 < Y := by linarith
  have analytic_approx : 1 ≤ T := (one_le_pow₀ hx1).trans hW.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hW.t_pow_le_h
  have one_le_ht : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_log_pos_3 : 0 ≤ Real.log Y := Real.log_nonneg h_r_bound_le_qy
  have h_log_y_eq : Real.log Y ≤ B * Real.log x := hW.log_y_bound_4
  have h_degree_bound_10 : 0 ≤ B * Real.log x := h_log_pos_3.trans h_log_y_eq
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right h_last_bound_3).mp h_degree_bound_10
  have log_ht_nonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg one_le_ht
  have h_bound_inequality : (1 : ℝ) ≤ mk_renaming_perm := by exact_mod_cast h_aeval_eq_submodule
  have log_mul_split : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.log_threshold_bound_2
    have h2 : 1 * Real.log (h * T) ≤ mk_renaming_perm * Real.log (h * T) := mul_le_mul_of_nonneg_right h_bound_inequality log_ht_nonneg
    linarith
  have h_log_abs_norm : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
    linarith
  have tau_im_bound : Y ≤ Real.exp (B * Real.log x) := log_bound_exp log_height_nonneg h_log_y_eq
  have log_exp_bound : h * T ≤ Real.exp (B * Real.log x) := log_bound_exp (by linarith) log_mul_split
  have h_one_le_t_pow_2 : T ≤ Real.exp (B * Real.log x) := log_bound_exp valuation_subring_integral h_log_abs_norm
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have nonneg_c_log : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) h_degree_bound_10
  have h_nonneg_log : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_last_bound_3.le
  have h_linear_bound_3 : (four_element_fin_vector C : ℝ) * n + 7 * n ≤ side := by
    have := h_c_sq_bound
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have h_norm_bound_8 : four_element_fin_vector C * n + 7 * n ≤ side := by
    have : ((four_element_fin_vector C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = four_element_fin_vector C * n := ⟨_, rfl⟩
  rw [← hP] at h_norm_bound_8
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.e1_2, ← hP]; omega
  have h_e1_le_side : e₁ ≤ side := by omega
  have h_e1_le_eq : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have h_encode_eq : (e₁ : ℝ) + four_element_fin_vector C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have half_side_le_e1 : (side : ℝ) / 2 ≤ e₁ := by
    have := h_c_sq_bound
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have log_cubed_bound_2 : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.log_cubed_le_side
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg spectrum_map_comp)]
      exact le_mul_of_one_le_right (Real.log_nonneg spectrum_map_comp) l_ne_one
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_last_bound_3.le
    have eval_rename_sum_inr_eq_aeval_map : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_last_bound_3.le
    have bounded_rational_projection_from_linear_map : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (by positivity)
    have bounded_height_and_index_main_implication : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have h_schmidt_cond : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have h_log_six_nonneg : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul h_log_six_nonneg h_log_six_nonneg (by linarith) (by linarith)
    have i_two_ge_one : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq h_log_two_nonneg_2.le
    have alpha_plus_three_le_two_pow_i_two : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h_log_two_nonneg.le (by positivity)
    have index_type_d_lower_bound_one : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have h_schmidt_subspace : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right h_schmidt_cond h_last_bound_3.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have h_nonvanishing_5 : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 nonneg_c_log
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left h_schmidt_subspace (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right log_cubed_bound_2 h_log_two_nonneg_2.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) h_log_two_nonneg_2.le
    linarith
  have h_nonneg_log_expr : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg spectrum_map_comp) (mul_nonneg (by linarith) h_last_bound_3.le))
  have h_nonneg_product_47 : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) h_degree_bound_10
  have evals_vanish : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [pow_two_as_exp]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (pow_bound_exp log_height_nonneg.le tau_im_bound _) (pow_bound_exp (by linarith) log_exp_bound _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have integral_valuation_lift_exists : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le spectrum_map_comp this
  have h_infinite_place : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← h_infinite_place, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := radius_bound_2
  have h_finrank_sum : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [integral_valuation_lift_exists, pow_two_as_exp]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (pow_bound_exp (by linarith) hwe _) (pow_bound_exp valuation_subring_integral.le h_one_le_t_pow_2 _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have t_plus_s1_ne : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [pow_two_as_exp]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := pow_bound_exp valuation_subring_integral.le h_one_le_t_pow_2 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have reduction_coordinate_height_dichotomy : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (k_plus_one_le_two_pow r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) h_finrank_sum
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have strong_kernel_prop : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ spectrum_map_comp hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) strong_kernel_prop n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.kappa_threshold, f_i]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have h_diag_im_lower_bound : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast h_finrank_sum
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have h_log_finrank_le : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log h_diag_im_lower_bound hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have h_j_bound_2 : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have H_product_rule : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right h_j_bound_2 (by linarith)
      rw [pow_two_as_exp, Real.rpow_def_of_pos h_diag_im_lower_bound]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right h_log_finrank_le (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [pow_two_as_exp]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := pow_bound_exp valuation_subring_integral.le h_one_le_t_pow_2 _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have reduction_coordinate_height_dichotomy : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, four_element_fin_vector, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h_e0_le_ceil : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have h_gamma_prop : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast h_e1_le_eq
    linarith
  have h_eq_le_side : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.eta_bound_7
  have eta_le_one : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply eta_le_s_neg_three (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right h_e0_le_ceil.le (by linarith)
    linarith
  have h_lift_solution : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply eta_le_s_neg_three (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right h_gamma_prop.le (by linarith)
    linarith
  refine ⟨evals_vanish.trans (pow_le_pow_right₀ (by norm_num) h_e1_le_side), eta_le_one, by omega, h4,
    evals_vanish.trans (pow_le_pow_right₀ (by norm_num) h_e1_le_eq), reduction_coordinate_height_dichotomy, h7, ?_, h_lift_solution⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_r_bound_le_qy (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := evals_vanish

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
