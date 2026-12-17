module
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

namespace power_ceil_exp_bounds

theorem pow_le_pow_of_le_exponent_power_ceil_exp_bounds {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem nat_ceil_le_two_mul_power_ceil_exp_bounds {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem exp_neg_keta_le_three_pow {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (eta_le_one : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have nonvanishing_log_representation : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, nonvanishing_log_representation, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 eta_le_one
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end power_ceil_exp_bounds

theorem threshold_existence_with_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (hp_decomp ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ hp_decomp) ∧
      (C ≤ h_witness_76) ∧
      ((x ^ (-A₁))⁻¹ ≤ h_witness_76) ∧
      (side * Real.log 2 ≤ h_witness_76) ∧
      (hp_decomp ^ C * (N₀ * κ : ℕ) ≤ h_witness_76) ∧
      (Real.exp (-(k₀ * η)) ≤ subgroup_exists) ∧
      (subgroup_exists ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ subgroup_exists) ∧
      (h_witness_76 ^ C ≤ subgroup_exists) ∧
      (Real.exp (-(k₀ * η)) ≤ real_param) ∧
      (eq₂ * Real.log 2 ≤ real_param) ∧
      (subgroup_exists ^ C * N' ≤ real_param) ∧
      ((10 * (subgroup_exists ^ C * N') + real_param ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun mk_renaming_perm _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := construction_combined_bounds C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have beta_t_bound : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h_relaxation, h12, h23, im_lower_bound_relaxation, -, h_kappa_3, -, h_kappa_ge_one, -, -, -, -, -, depth_bound_hypothesis, -, -, -, -, hc_quotient, -⟩ :=
    hx₀ x hx0 η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw
  have hxpos : 0 < x := by linarith
  have h_one_le_norm : 100 ≤ hp_decomp := beta_t_bound.trans h_relaxation
  have h_g_prop : 100 ≤ h_witness_76 := h_one_le_norm.trans h12
  have h_existence : 100 ≤ subgroup_exists := h_g_prop.trans h23
  have h_pos_15 : 0 < hp_decomp := by linarith
  have h_pos_bound : 0 < subgroup_exists := by linarith
  have hA₁ : 20 ≤ A₁ := h0.a1_lower_bound
  have hC : 1 ≤ C := h0.c_lower_bound_3
  have hK : C + 2 * A₁ + 30 ≤ (ceil_t_pow C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [ceil_t_pow]
    push_cast
    linarith
  have e2 : h_witness_76 = hp_decomp ^ ceil_t_pow C A₁ := by rw [hw.eq_iter, hw.clamped_exp_eq, iterated_power_one]
  have eval_rename_sum_inr_eq_aeval_map : subgroup_exists = h_witness_76 ^ ceil_t_pow C A₁ := by rw [hw.iterated_power_eq, hw.eq_iter, iterated_power_two]
  have bounded_rational_projection_from_linear_map : real_param = subgroup_exists ^ (30 * ceil_t_pow C A₁) := by rw [hw.eq_5_x, hw.iterated_power_eq, iterated_power_three]
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_two_gt : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_log_bound_121 : (side : ℝ) * Real.log 2 ≤ hp_decomp := by
    have := mul_le_mul_of_nonneg_left h_log_two_nonneg (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have h_log_nonneg_29 : eq₂ ≤ side := by rw [hw.eq_two_def]; exact (Nat.sub_le _ _).trans heq
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ hp_decomp := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h_log_two_gt).trans h_log_bound_121
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have pow_sq_le_kappa : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.kappa_threshold, f_i, hy]
    exact Nat.le_ceil _
  have h_kappa_prop_2 : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.kappa_threshold, f_i, hy]
    exact power_ceil_exp_bounds.nat_ceil_le_two_mul_power_ceil_exp_bounds (by nlinarith)
  have h_pow_le_n_zero : hp_decomp ^ 25 ≤ N₀ := by
    rw [hw.n_zero_product, power_25_ceil, ← hw.clamped_exp_eq]
    exact Nat.le_ceil _
  have h_pow_ge_one : 1 ≤ hp_decomp ^ 25 := one_le_pow₀ (by linarith)
  have n0_le_n : (N₀ : ℝ) ≤ 2 * hp_decomp ^ 25 := by
    rw [hw.n_zero_product, power_25_ceil, ← hw.clamped_exp_eq]
    exact power_ceil_exp_bounds.nat_ceil_le_two_mul_power_ceil_exp_bounds h_pow_ge_one
  have h_one_le_2 : (1 : ℝ) ≤ κ := by exact_mod_cast h_kappa_ge_one
  have nat_cast_mul_eq : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have h_kappa_le_scaled : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [nat_cast_mul_eq]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_pow_bound_27 : hp_decomp ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [nat_cast_mul_eq]
    exact h_pow_le_n_zero.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_one_le_2)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ h_witness_76 := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.eta_lower_bound_2
  have eta_le_one : η ≤ 1 :=
    h0.eta_bound_7.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have exp_nilpotent_intertiner : Real.exp (-(k₀ * η)) ≤ subgroup_exists := by
    have := power_ceil_exp_bounds.exp_neg_keta_le_three_pow (by linarith) hη eta_le_one hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ hp_decomp ^ A₁ := Real.rpow_le_rpow hxpos.le h_relaxation (by linarith)
  have h_tendsto_sum : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have boolean_component_weight : 0 ≤ hp_decomp ^ C := Real.rpow_nonneg h_pos_15.le _
  have hw' : 0 ≤ hp_decomp ^ A₁ := Real.rpow_nonneg h_pos_15.le _
  have h_kappa_identity : (κ : ℝ) ≤ 2 * (hp_decomp ^ A₁ * hp_decomp ^ A₁) := by
    have := pow_le_pow_left₀ h_tendsto_sum hu 2
    rw [sq (hp_decomp ^ A₁)] at this
    linarith
  have reduction_coordinate_height_dichotomy : hp_decomp ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ h_witness_76 := by
    have house_pow_le_pow_house : hp_decomp ^ (C + A₁ + A₁ + 27) = hp_decomp ^ C * hp_decomp ^ A₁ * hp_decomp ^ A₁ * hp_decomp ^ (27 : ℕ) := by
      rw [Real.rpow_add h_pos_15, Real.rpow_add h_pos_15, Real.rpow_add h_pos_15,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_a4_ne_zero : (4 : ℝ) ≤ hp_decomp ^ 2 := by nlinarith
    have H_product_rule : (N₀ : ℝ) * κ ≤ (2 * hp_decomp ^ 25) * (2 * (hp_decomp ^ A₁ * hp_decomp ^ A₁)) :=
      mul_le_mul n0_le_n h_kappa_identity (Nat.cast_nonneg _) (by linarith)
    rw [nat_cast_mul_eq, e2]
    calc hp_decomp ^ C * ((N₀ : ℝ) * κ) ≤ hp_decomp ^ C * ((2 * hp_decomp ^ 25) * (2 * (hp_decomp ^ A₁ * hp_decomp ^ A₁))) :=
          mul_le_mul_of_nonneg_left H_product_rule boolean_component_weight
      _ = 4 * (hp_decomp ^ 25 * (hp_decomp ^ C * hp_decomp ^ A₁ * hp_decomp ^ A₁)) := by ring
      _ ≤ hp_decomp ^ 2 * (hp_decomp ^ 25 * (hp_decomp ^ C * hp_decomp ^ A₁ * hp_decomp ^ A₁)) :=
          mul_le_mul_of_nonneg_right h_a4_ne_zero
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg boolean_component_weight hw') hw'))
      _ = hp_decomp ^ (C + A₁ + A₁ + 27) := by rw [house_pow_le_pow_house]; ring
      _ ≤ hp_decomp ^ ceil_t_pow C A₁ := power_ceil_exp_bounds.pow_le_pow_of_le_exponent_power_ceil_exp_bounds (by linarith) (by linarith)
  have power_bound_le_nprime : subgroup_exists ^ (25 * C) ≤ N' := by
    rw [hw.poly_g_bound, scaled_power_ceil, ← hw.iterated_power_eq]
    exact Nat.le_ceil _
  have linear_bound_sq : 1 ≤ subgroup_exists ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * subgroup_exists ^ (25 * C) := by
    rw [hw.poly_g_bound, scaled_power_ceil, ← hw.iterated_power_eq]
    exact power_ceil_exp_bounds.nat_ceil_le_two_mul_power_ceil_exp_bounds linear_bound_sq
  have h13 : subgroup_exists ^ C * N' ≤ real_param := by
    have h_projection_2 : 0 ≤ subgroup_exists ^ C := Real.rpow_nonneg h_pos_bound.le _
    have house_pow_le_pow_house : subgroup_exists ^ (1 + C + 25 * C) = subgroup_exists * (subgroup_exists ^ C * subgroup_exists ^ (25 * C)) := by
      rw [Real.rpow_add h_pos_bound, Real.rpow_add h_pos_bound, Real.rpow_one]
      ring
    rw [bounded_rational_projection_from_linear_map]
    calc subgroup_exists ^ C * (N' : ℝ) ≤ subgroup_exists ^ C * (2 * subgroup_exists ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le h_projection_2
      _ = 2 * (subgroup_exists ^ C * subgroup_exists ^ (25 * C)) := by ring
      _ ≤ subgroup_exists * (subgroup_exists ^ C * subgroup_exists ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h_projection_2 (by linarith))
      _ = subgroup_exists ^ (1 + C + 25 * C) := house_pow_le_pow_house.symm
      _ ≤ subgroup_exists ^ (30 * ceil_t_pow C A₁) := power_ceil_exp_bounds.pow_le_pow_of_le_exponent_power_ceil_exp_bounds (by linarith) (by push_cast; linarith)
  have one_minus_s_sq : (10 * (subgroup_exists ^ C * N') + real_param ^ C) ^ 2 ≤ N'' := by
    rw [hw.n_double_prime, composite_ceil, ← hw.poly_g_bound, ← hw.iterated_power_eq, ← hw.eq_5_x]
    exact Nat.le_ceil _
  have eval_sum_result : h_witness_76 ^ C ≤ subgroup_exists := by
    rw [eval_rename_sum_inr_eq_aeval_map]
    exact power_ceil_exp_bounds.pow_le_pow_of_le_exponent_power_ceil_exp_bounds (by linarith only [h_g_prop]) (by linarith only [hK, hA₁])
  exact ⟨h_pow_bound_27, h_log_bound_121, hc_quotient.trans (h_relaxation.trans h12), h4, h_log_bound_121.trans h12, reduction_coordinate_height_dichotomy, exp_nilpotent_intertiner, power_bound_le_nprime,
    (eval2_homogeneous_scaling_compatible_embedding_lifting eq' heq).trans (h12.trans h23), eval_sum_result, exp_nilpotent_intertiner.trans im_lower_bound_relaxation,
    (eval2_homogeneous_scaling_compatible_embedding_lifting eq₂ h_log_nonneg_29).trans (h12.trans (h23.trans im_lower_bound_relaxation)), h13, one_minus_s_sq⟩

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
