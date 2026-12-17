module
public import Proofs.nested_bound_construction
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

theorem power_two_times_T10_bound {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem existence_of_threshold_with_power_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun mk_renaming_perm h_aeval_eq_submodule B => ?_⟩
  by_cases h_threshold_pos : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_4 h_threshold_pos⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (four_element_fin_vector C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := log_poly_dominated_by_power K ϑ h_threshold_pos
  refine ⟨x₀, fun x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨power_bound_9, k_log_pos, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have h_c4_zero : (0 : ℝ) ≤ four_element_fin_vector C := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have l_ne_one : 1 ≤ Real.log x := le_trans hK1 k_log_pos
  have hx1 : 1 ≤ x := h0.h_x_at_least_one
  have h_log_bound_91 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ l_ne_one (by norm_num)
  have h_witness_37 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ l_ne_one (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans power_bound_9 h0.h_threshold_8
  have h_log_bound_22 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left h_log_bound_91 (by linarith)) hn_ge
  have h_log_bound_69 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.sc_T_lower_bound
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hW.t_pow_le_h
  have valuation_subring_integral : 0 < T := by linarith
  have one_le_ht : 1 ≤ h * T := by nlinarith
  have sc_t_le_h : 0 < h * T := by linarith
  have h_log_bound_51 : 0 ≤ Real.log (h * T) := Real.log_nonneg one_le_ht
  have h_u_exists : Real.log T ≤ Real.log (h * T) := Real.log_le_log valuation_subring_integral (by nlinarith)
  have h_bound_inequality : (c : ℝ) + 10 ≤ mk_renaming_perm := by exact_mod_cast h_aeval_eq_submodule
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (mk_renaming_perm : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.log_threshold_bound_2
  have h_degree_bound_10 : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have h_log_two_nonneg : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have eval_sum_result : (10 : ℝ) * Real.log (h * T) ≤ mk_renaming_perm * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_bound_51
  have hcc : (c : ℝ) * Real.log (h * T) ≤ mk_renaming_perm * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_bound_51
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have t_plus_s1_ne : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos valuation_subring_integral _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_c_sq_bound : 3 ≤ four_element_fin_vector C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have log_x_cubic_bound : (four_element_fin_vector C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at k_log_pos; linarith
  have finrank_eq_2 : ((four_element_fin_vector C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right log_x_cubic_bound quadratic_form_real_part_nonnegativity
    have hs := h0.log_cubed_le_side
    linarith
  have h_prime_contains : four_element_fin_vector C * n + 6 * n ≤ side := by
    have : ((four_element_fin_vector C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ four_element_fin_vector C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + four_element_fin_vector C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.e1_2
    have h3 := hw.eq_two_def
    have h4 := hw.e_prime_def
    have h5 := hw.e3_def
    generalize four_element_fin_vector C * n = p at h2 h_prime_contains hnp ⊢
    omega
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality, ackermann_7_realization, ackermann_8_realization⟩ := key
  have h_e_def_2 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have z_sub_x_ne_zero : ((e₃ + 6 * n + four_element_fin_vector C * n : ℕ) : ℝ) = side := by rw [ackermann_8_realization]
    push_cast at z_sub_x_ne_zero
    have hs := h0.log_cubed_le_side
    linarith
  have h_r_bound_le_qy : 1 ≤ Y := hW.h_y_bound
  have log_height_nonneg : 0 < Y := by linarith
  have h_log_nonneg_18 : 0 ≤ Real.log Y := Real.log_nonneg h_r_bound_le_qy
  have h_extra_bound_2 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_y_bound_4 h_degree_bound_10
  have reduction_coordinate_height_dichotomy : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos log_height_nonneg _) (pow_pos sc_t_le_h _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos log_height_nonneg _).ne' (pow_pos sc_t_le_h _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at k_log_pos; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have abs_b_log_x_nonneg : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have log_cubic_bound_2 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have a_le_t_minus_invR_times_J_with_Q : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right log_cubic_bound_2 quadratic_form_real_part_nonnegativity
    have ackermann_bound_by_A : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left h_log_two_nonneg.le he0
    have iterate_ack_four_le_ack_six : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 abs_b_log_x_nonneg
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left h_extra_bound_2 (by linarith)
    linarith
  have h_sub_ne_zero : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ reduction_coordinate_height_dichotomy
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_r_bound_le_qy (by omega)) (pow_nonneg sc_t_le_h.le _)
  exact ⟨power_two_times_T10_bound ceiling_quotient_formula t_plus_s1_ne, power_two_times_T10_bound degree_formula_local_embedding_approximation t_plus_s1_ne, power_two_times_T10_bound unit_shift_lemma t_plus_s1_ne,
    power_two_times_T10_bound pair_four_eq_neg_2 t_plus_s1_ne, power_two_times_T10_bound pair_five_eq_inv t_plus_s1_ne, reduction_coordinate_height_dichotomy, bounded_isotropic_set_cardinality,
    power_two_times_T10_bound ackermann_7_realization t_plus_s1_ne, h_sub_ne_zero⟩

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
