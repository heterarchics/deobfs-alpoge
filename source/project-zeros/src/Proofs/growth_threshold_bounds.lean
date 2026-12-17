module
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

private theorem main_bound_under_growth_conditions {c mk_renaming_perm : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (h_aeval_eq_submodule : p * c ≤ mk_renaming_perm) (hT : x ^ mk_renaming_perm ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (h_cc_nonzero : 0 < η) (h_extra_43 : η ≤ x ^ (-(4 : ℝ)))
    (h_sep : n * Real.log Y ≤ Θ) (h_mem_t : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    parameter_constraints_construction_threshold_bounds_2 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, h_sep, h_mem_t, h_cc_nonzero, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (mk_renaming_perm : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h_aeval_eq_submodule
      _ = x ^ mk_renaming_perm := Real.rpow_natCast x mk_renaming_perm
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_x_le_shift : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at h_extra_43
    calc η ≤ (x ^ 4)⁻¹ := h_extra_43
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) h_x_le_shift
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem existence_of_threshold_with_four_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (parameter_constraints_construction_threshold_bounds_2 c hp_decomp T h Y η n (L * (m + 1))) ∧
      (parameter_constraints_construction_threshold_bounds_2 c h_witness_76 T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (parameter_constraints_construction_threshold_bounds_2 c subgroup_exists T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (parameter_constraints_construction_threshold_bounds_2 c real_param T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈log_scale_factor C A₁ a * c⌉₊ + 1, fun mk_renaming_perm h_aeval_eq_submodule B => ?_⟩
  by_cases h_threshold_pos : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_4 h_threshold_pos⟩
  obtain ⟨x₁, hx₁⟩ := construction_combined_bounds C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := log_poly_dominated_by_power (|B| + 2) ϑ h_threshold_pos
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have beta_t_bound : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have j_inv_variant_div : 1 ≤ x := by linarith
  obtain ⟨f1, symmetry_instance_2, h_linear_comb_lt, h_witness_75, h_obtained_cond, -, -, -, -, -, -, -, h_remaining_4, -, h_extra_22, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw
  obtain ⟨choice_H_plus_one_le_2_b, def_index_map, h_remainder⟩ := hx₂ x hx2
  have h_coeff_le_seq : log_scale_factor C A₁ a * c ≤ mk_renaming_perm := by
    have h1 : log_scale_factor C A₁ a * c ≤ (⌈log_scale_factor C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈log_scale_factor C A₁ a * c⌉₊ : ℝ) ≤ mk_renaming_perm := by exact_mod_cast le_trans (Nat.le_succ _) h_aeval_eq_submodule
    linarith
  have h_one_le_index : (1 : ℝ) ≤ mk_renaming_perm := by exact_mod_cast le_trans (Nat.le_add_left 1 _) h_aeval_eq_submodule
  have linear_le_tower : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have h_last_bound_3 : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow j_inv_variant_div (by norm_num)
  have h_witness_37 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg h_last_bound_3 (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have h_degree_bound_10 : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left h_witness_37 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have log_power_bound_4 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left h_degree_bound_10 (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := h_remainder
  have hb_ne_zero : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) h_last_bound_3) hp1) log_power_bound_4
  have h_lin_form_bound : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_last_bound_3
  have h_sep : (n : ℝ) * Real.log Y ≤ x := by
    have h_log_nonneg_18 : 0 ≤ Real.log Y := Real.log_nonneg hW.h_y_bound
    have h_extra_bound_2 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_y_bound_4 h_lin_form_bound
    exact le_trans (mul_le_mul h0.n_le_two_en h_extra_bound_2 h_log_nonneg_18 (Real.rpow_nonneg hx0 _)) log_power_bound_4
  have h_mem_t : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ mk_renaming_perm * Real.log (h * T) := le_mul_of_one_le_left hpos.le h_one_le_index
      linarith [hW.log_threshold_bound_2]
  have three_component_ne_zero : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le three_component_ne_zero h0.eta_lower_bound_2
  have h_eta : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ three_component_ne_zero h0.eta_lower_bound_2
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have reduction_coordinate_height_dichotomy : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.h_threshold_8]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.m_leq_D_n
    linarith
  have imaginary_part_inequality : a + 1 ≤ max_a_four_plus_two a := by unfold max_a_four_plus_two; linarith [le_max_left a 4]
  have a6_coefficient_formula : 6 ≤ max_a_four_plus_two a := by unfold max_a_four_plus_two; linarith [le_max_right a 4]
  have h_defect_lower_bound : hp_decomp = x ^ max_a_four_plus_two a := by rw [hw.clamped_exp_eq]; rfl
  have mf_height_exponent_bound : h_witness_76 = hp_decomp ^ ceil_t_pow C A₁ := by rw [hw.eq_iter, hw.clamped_exp_eq]; rfl
  have theta_cubed_bound : subgroup_exists = h_witness_76 ^ ceil_t_pow C A₁ := by rw [hw.iterated_power_eq, hw.eq_iter]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ ceil_t_pow C A₁ := by unfold ceil_t_pow; omega
  have hK2 : 2 ≤ ceil_t_pow C A₁ := by unfold ceil_t_pow; omega
  have h_lower_bound_22 : 100 ≤ hp_decomp := by linarith
  have h_theta_ge_ten : 0 ≤ hp_decomp := by linarith
  have h_pow_le_bound_4 : x ^ a ≤ hp_decomp := by
    rw [h_defect_lower_bound]; exact Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith)
  have pow_mul_le : x ^ a * x ≤ hp_decomp := by
    rw [h_defect_lower_bound, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le j_inv_variant_div imaginary_part_inequality
  have valuation_bound_submodule_2 : (N₀ : ℝ) ≤ hp_decomp ^ 26 := by
    have hN : N₀ = ⌈hp_decomp ^ 25⌉₊ := by rw [hw.n_zero_product, hw.clamped_exp_eq]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg h_theta_ge_ten 25)
    have hp : 1 ≤ hp_decomp ^ 25 := one_le_pow₀ (by linarith)
    have lam_ge_hundred := mul_le_mul_of_nonneg_left h_lower_bound_22 (by linarith : (0 : ℝ) ≤ hp_decomp ^ 25)
    have h_pos_anti : hp_decomp ^ 26 = hp_decomp ^ 25 * hp_decomp := pow_succ hp_decomp 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ hp_decomp ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.kappa_threshold]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have h_chart_def : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow j_inv_variant_div (by linarith [h0.a1_lower_bound])
    have hy : x ^ A₁ ≤ hp_decomp ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (max_a_four_plus_two a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le j_inv_variant_div
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ max_a_four_plus_two a - 1) h_poly_coeff_nonneg,
                (by ring : max_a_four_plus_two a * ⌈A₁⌉₊ = (max_a_four_plus_two a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ max_a_four_plus_two a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = hp_decomp ^ ⌈A₁⌉₊ := by rw [h_defect_lower_bound]
    have hy2 : (x ^ A₁) ^ 2 ≤ (hp_decomp ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (hp_decomp ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have lam_ge_hundred := mul_le_mul_of_nonneg_left h_lower_bound_22 hP0
    have h_frac_eq : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : hp_decomp ^ (2 * ⌈A₁⌉₊ + 1) = (hp_decomp ^ ⌈A₁⌉₊) ^ 2 * hp_decomp := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ hp_decomp :=
    le_trans (mul_le_mul h0.pointwise_bound hr (by positivity) (Real.rpow_nonneg hx0 _)) pow_mul_le
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ h_witness_76 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ hp_decomp * hp_decomp ^ 26 * hp_decomp ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr valuation_bound_submodule_2 (by positivity) h_theta_ge_ten) hκ (by positivity)
            (mul_nonneg h_theta_ge_ten (pow_nonneg h_theta_ge_ten _))
      _ = hp_decomp ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ hp_decomp ^ ceil_t_pow C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = h_witness_76 := mf_height_exponent_bound.symm
  have h_theta_lower : 1 ≤ h_witness_76 := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ subgroup_exists := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_witness_76 * h_witness_76 :=
          mul_le_mul hM2 (hr.trans (f1.trans symmetry_instance_2)) (by positivity) (by linarith)
      _ = h_witness_76 ^ 2 := by ring
      _ ≤ h_witness_76 ^ ceil_t_pow C A₁ := pow_le_pow_right₀ h_theta_lower hK2
      _ = subgroup_exists := theta_cubed_bound.symm
  have hP : real_param ≤ x ^ log_scale_factor C A₁ a := h_obtained_cond
  have h_inv_eta_le_theta : η⁻¹ ≤ hp_decomp := h_eta.trans h_pow_le_bound_4
  have h_mem_support : x ≤ h_witness_76 := f1.trans symmetry_instance_2
  have hx3 : x ≤ subgroup_exists := h_mem_support.trans h_linear_comb_lt
  have h_x_le_shift : x ≤ real_param := hx3.trans h_witness_75
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine main_bound_under_growth_conditions beta_t_bound f1 (symmetry_instance_2.trans (h_linear_comb_lt.trans (h_witness_75.trans hP))) h_coeff_le_seq hW.sc_T_lower_bound ?_ h_inv_eta_le_theta h_cc_nonzero
      h0.eta_bound_7 (h_sep.trans f1) (h_mem_t.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.pointwise_bound hm (by positivity) (Real.rpow_nonneg hx0 _)) pow_mul_le
  · exact main_bound_under_growth_conditions beta_t_bound h_mem_support (h_linear_comb_lt.trans (h_witness_75.trans hP)) h_coeff_le_seq hW.sc_T_lower_bound (by exact_mod_cast hM2)
      (h_inv_eta_le_theta.trans symmetry_instance_2) h_cc_nonzero h0.eta_bound_7 (h_sep.trans h_mem_support) (h_mem_t.trans h_mem_support) hn2
  · exact main_bound_under_growth_conditions beta_t_bound hx3 (h_witness_75.trans hP) h_coeff_le_seq hW.sc_T_lower_bound (by exact_mod_cast hM3)
      (h_inv_eta_le_theta.trans (symmetry_instance_2.trans h_linear_comb_lt)) h_cc_nonzero h0.eta_bound_7 (h_sep.trans hx3) (h_mem_t.trans hx3) hn2
  · exact main_bound_under_growth_conditions beta_t_bound h_x_le_shift hP h_coeff_le_seq hW.sc_T_lower_bound h_remaining_4
      (h_inv_eta_le_theta.trans (symmetry_instance_2.trans (h_linear_comb_lt.trans h_witness_75))) h_cc_nonzero h0.eta_bound_7 (h_sep.trans h_x_le_shift) (h_mem_t.trans h_x_le_shift) hn2

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
