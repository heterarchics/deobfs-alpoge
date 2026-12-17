module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.power_error_bounds

theorem power_t_bound {T β matrix_entrywise_analytic_analytic_matrix_implicit_function k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_key_result_3 : β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * matrix_entrywise_analytic_analytic_matrix_implicit_function * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / matrix_entrywise_analytic_analytic_matrix_implicit_function ≤
      9 * T ^ (-3 : ℤ) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_poly_coeff_nonneg : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function := by linarith
  have beta_ne_zero : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr valuation_subring_integral
  have h_t_eq_s : T * y = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have bilinear_vanishing_main_implication : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have opaque_ten_hypothesis_implication_chain : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have g_inverse_lipschitz : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [bilinear_vanishing_main_implication, opaque_ten_hypothesis_implication_chain, g_inverse_lipschitz]
  have hss : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have sqrt_t_y_sqrt_t : √T * y * √T = 1 := by rw [mul_right_comm, hss, h_t_eq_s]
  have h_kronecker_bound : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs h_kronecker_bound
    linarith
  have opaque_X_property_from_group_data : 2 * (k * matrix_entrywise_analytic_analytic_matrix_implicit_function * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [opaque_X_property_from_group_data, h_t_eq_s, one_pow, one_mul]
  have h_y_sq_add_six_ne_zero : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (4 * y ^ 6) ≤ (3 * matrix_entrywise_analytic_analytic_matrix_implicit_function * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h_poly_coeff_nonneg.le h_y_sq_add_six_ne_zero.le) (sub_nonneg.2 h_key_result_3),
      mul_nonneg (mul_nonneg h_poly_coeff_nonneg.le h_y_sq_add_six_ne_zero.le) beta_ne_zero]
  have h4 : √(2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * matrix_entrywise_analytic_analytic_matrix_implicit_function * y ^ 3 := by
    calc _ ≤ √((3 * matrix_entrywise_analytic_analytic_matrix_implicit_function * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * matrix_entrywise_analytic_analytic_matrix_implicit_function * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ h_poly_coeff_nonneg]; linarith
  have reduction_coordinate_height_dichotomy : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem main_error_bound_power_error_bounds {linear_combination_map_modular_lift_approximations T β ε t nz base_x_squared epsilon_param_2 o₂ delta_mul_preserves_relation h_error_bound_4 Q power_error_bound o₁ g : ℝ} (hT : 100 ≤ linear_combination_map_modular_lift_approximations) (h_indep_family_2 : T = linear_combination_map_modular_lift_approximations ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * linear_combination_map_modular_lift_approximations) ≤ ε) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ β * linear_combination_map_modular_lift_approximations ^ 3) (norm_nonneg_z : 0 ≤ nz) (hz : nz ≤ β * linear_combination_map_modular_lift_approximations ^ 4)
    (phi_zero : 0 ≤ base_x_squared) (hΦ : base_x_squared ≤ linear_combination_map_modular_lift_approximations ^ 3) (h_orthogonal_nilpotent : 0 ≤ epsilon_param_2) (hω : epsilon_param_2 ≤ 2 * linear_combination_map_modular_lift_approximations ^ 3) (h_o2_nonneg : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (h_delta_nonneg : 0 ≤ delta_mul_preserves_relation) (h_special_eigvec_2 : delta_mul_preserves_relation ≤ linear_combination_map_modular_lift_approximations ^ (-145 : ℤ)) (h_log_height_nonneg_2 : 0 ≤ Q) (hQ : Q ≤ 3 * linear_combination_map_modular_lift_approximations ^ 3)
    (h_last_bound_4 : 0 ≤ h_error_bound_4) (hl : h_error_bound_4 ≤ 3 * β * linear_combination_map_modular_lift_approximations ^ 3) (order_k_property : power_error_bound = 20 * β * T ^ (-20 : ℤ)) (tail_sum_nonneg : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (base_x_squared + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ h_error_bound_4 * delta_mul_preserves_relation + Q * (20 * β * T ^ (-20 : ℤ)) + β * (base_x_squared + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * delta_mul_preserves_relation - -power_error_bound + o₂ * (nz + ε * base_x_squared) + epsilon_param_2 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * linear_combination_map_modular_lift_approximations ^ (-31 : ℤ) := by
  subst h_indep_family_2 order_k_property
  have valuation_subring_integral : 0 < linear_combination_map_modular_lift_approximations := by linarith
  have beta_ne_zero : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have beta_upper_bound : β ≤ ε * (2 * linear_combination_map_modular_lift_approximations) := (div_le_iff₀ (by positivity)).mp hε
  set x := linear_combination_map_modular_lift_approximations⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr valuation_subring_integral
  have eval_nonzero_3 : linear_combination_map_modular_lift_approximations * x = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have valuation_ring_hom_prop : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have h_cd_positive : ∀ n : ℕ, 0 ≤ linear_combination_map_modular_lift_approximations ^ n := fun n => pow_nonneg valuation_subring_integral.le n
  have red : ∀ k m : ℕ, linear_combination_map_modular_lift_approximations ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, eval_nonzero_3, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le valuation_ring_hom_prop (Nat.succ_ne_zero m)).trans hx1
  have power_decay_2 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have g_inverse_lipschitz : (linear_combination_map_modular_lift_approximations ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have opaque_ten_hypothesis_implication_chain : (linear_combination_map_modular_lift_approximations ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have bilinear_vanishing_main_implication : (linear_combination_map_modular_lift_approximations ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have e2_of_zero : (linear_combination_map_modular_lift_approximations ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have h_lift_pow : linear_combination_map_modular_lift_approximations ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have h_delta_pow_succ : linear_combination_map_modular_lift_approximations ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [g_inverse_lipschitz] at ho₂
  rw [opaque_ten_hypothesis_implication_chain] at ho₁
  rw [opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication, e2_of_zero] at hg
  rw [h_lift_pow] at h_special_eigvec_2
  rw [e2_of_zero, h_delta_pow_succ]
  have analytic_approx_3 : 1 ≤ linear_combination_map_modular_lift_approximations ^ 3 := one_le_pow₀ (by linarith)
  have prop_39 : base_x_squared + 1 ≤ 2 * linear_combination_map_modular_lift_approximations ^ 3 := by linarith
  have hA : t * delta_mul_preserves_relation ≤ 2 * ε * x ^ 141 :=
    calc t * delta_mul_preserves_relation ≤ (β * linear_combination_map_modular_lift_approximations ^ 3) * x ^ 145 := mul_le_mul ht h_special_eigvec_2 h_delta_nonneg (mul_nonneg beta_ne_zero (h_cd_positive 3))
      _ ≤ (ε * (2 * linear_combination_map_modular_lift_approximations) * linear_combination_map_modular_lift_approximations ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right beta_upper_bound (h_cd_positive 3)) (hxp 145)
      _ = 2 * ε * (linear_combination_map_modular_lift_approximations ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * linear_combination_map_modular_lift_approximations)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (linear_combination_map_modular_lift_approximations ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * linear_combination_map_modular_lift_approximations) * linear_combination_map_modular_lift_approximations ^ 4 := hz.trans (mul_le_mul_of_nonneg_right beta_upper_bound (h_cd_positive 4))
  have epsilon_cubed_bound : ε * base_x_squared ≤ ε * linear_combination_map_modular_lift_approximations ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * base_x_squared) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * base_x_squared) ≤ (9 * x ^ 90) * (ε * (2 * linear_combination_map_modular_lift_approximations) * linear_combination_map_modular_lift_approximations ^ 4 + ε * linear_combination_map_modular_lift_approximations ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg norm_nonneg_z (mul_nonneg hε0.le phi_zero))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (linear_combination_map_modular_lift_approximations ^ 5 * x ^ (5 + 85)) + 9 * ε * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : h_error_bound_4 * delta_mul_preserves_relation ≤ 3 * β * x ^ 142 :=
    calc h_error_bound_4 * delta_mul_preserves_relation ≤ (3 * β * linear_combination_map_modular_lift_approximations ^ 3) * x ^ 145 :=
        mul_le_mul hl h_special_eigvec_2 h_delta_nonneg (mul_nonneg (mul_nonneg (by norm_num) beta_ne_zero) (h_cd_positive 3))
      _ = 3 * β * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * linear_combination_map_modular_lift_approximations ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) beta_ne_zero) (hxp 600))
      _ = 60 * β * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have eta2_over_eta3_cubed : β * (base_x_squared + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (base_x_squared + 1) * x ^ 240 ≤ β * (2 * linear_combination_map_modular_lift_approximations ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prop_39 beta_ne_zero) (hxp 240)
      _ = 2 * β * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have analytic_zeta_polynomial_dependence_result : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * linear_combination_map_modular_lift_approximations ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (linear_combination_map_modular_lift_approximations ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := power_decay_2 142 454
  have s2 := power_decay_2 142 94
  have cancellation_mod_three := power_decay_2 142 123
  simp only [Nat.reduceAdd] at s1 s2 cancellation_mod_three
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have matrix_right_inverse := mul_le_mul_of_nonneg_left s1 beta_ne_zero
    have matrix_left_inverse := mul_le_mul_of_nonneg_left s2 beta_ne_zero
    have unit_shift_lemma := mul_le_mul_of_nonneg_left cancellation_mod_three beta_ne_zero
    linarith
  have h_valuation_eq_one_2 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (base_x_squared + 1) * x ^ 240 ≤ (2 * linear_combination_map_modular_lift_approximations ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right prop_39 (hxp 240)
      _ = 2 * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have h_lin_comb_eq : linear_combination_map_modular_lift_approximations * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have q_bracket_bound : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left h_valuation_eq_one_2 (sq_nonneg ε)
  have pm_identity : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have ev_negation_identity : ε * (β * x ^ 142) ≤ ε * (ε * (2 * linear_combination_map_modular_lift_approximations) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right beta_upper_bound (hxp 142)) hε0.le
  have four_arg_typed_product : ε * (ε * (2 * linear_combination_map_modular_lift_approximations) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← h_lin_comb_eq]; ring
  have existence_bound_nat_param := power_decay_2 140 96
  have iterated_ack_right_bound := power_decay_2 140 0
  simp only [Nat.reduceAdd] at existence_bound_nat_param iterated_ack_right_bound
  have field_extension_rational_function_closure := mul_le_mul_of_nonneg_left existence_bound_nat_param (sq_nonneg ε)
  have pointwise_has_witness := mul_le_mul_of_nonneg_left iterated_ack_right_bound (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have h_mono_bound_4 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have opaque_X_property_from_group_data : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4]
  have half_pow_sq : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : epsilon_param_2 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc epsilon_param_2 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * linear_combination_map_modular_lift_approximations ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω half_pow_sq (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_cd_positive 3))
      _ = 10 * ε * (linear_combination_map_modular_lift_approximations ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (power_decay_2 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (power_decay_2 31 567) hε0.le
  have l_fixes_vector_c := mul_le_mul_of_nonneg_left (power_decay_2 31 53) hε0.le
  have bracket_mul_vec_commute_phi := mul_le_mul_of_nonneg_left (power_decay_2 31 55) hε0.le
  have bracket_c_a_zero := mul_le_mul_of_nonneg_left (power_decay_2 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero
  have eps_x_pow_nonneg : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.power_error_bounds
