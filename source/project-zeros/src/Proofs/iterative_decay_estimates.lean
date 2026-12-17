module
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

private theorem iterative_error_bounds_for_small_y {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (corollary_Q : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (moller_character_formula : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have h_j_bound_2 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK corollary_Q
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have h_pow_split_7 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have h_div_rewrite_3 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have h_complexity_bound_8 : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have nonzero_weight_existence_main_implication_chains_2 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have h_mul_le_4 := mul_le_mul_of_nonneg_right (h_j_bound_2 19 (by norm_num)) (hpos 120)
  have h_mul_le_mul_12 := mul_le_mul_of_nonneg_right (h_j_bound_2 18 (by norm_num)) (hpos 120)
  have h_mul_le_bound := mul_le_mul_of_nonneg_right (h_j_bound_2 17 (by norm_num)) (hpos 120)
  have e6_weight_finset := mul_le_mul_of_nonneg_right (h_j_bound_2 6 (by norm_num)) (hpos 130)
  have h_pos_13 := hpos 120
  have hpos_at_130 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_pow_split_7] at hK; linarith
  · rw [h_div_rewrite_3] at hU; linarith
  · rw [h_complexity_bound_8] at hS; linarith
  · rw [nonzero_weight_existence_main_implication_chains_2] at hF; linarith

theorem main_decay_estimate_construction_threshold_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (C_r2_times_combined_plus_T_pow C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (sqrt_Nprime_times_scaled_bound C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (sqrt_Nprime_times_scaled_bound C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * log_scale_factor C A₁ a⌉₊ + 600, ?_⟩
  intro mk_renaming_perm h_aeval_eq_submodule B
  obtain ⟨x₁, hx₁⟩ := construction_combined_bounds C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, im_lower_bound_relaxation, h_point_bound, h_lower_bound_37, -, -, -, -, hN', big_ineq_result, -, -, hnx, radius_bound_2, -, -, hc_quotient, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw
  have beta_t_bound : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have h_pow_lower_2 : (600 : ℝ) ≤ mk_renaming_perm := by exact_mod_cast (show 600 ≤ mk_renaming_perm by omega)
  have h_sigma : 100 * log_scale_factor C A₁ a ≤ mk_renaming_perm :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * log_scale_factor C A₁ a⌉₊ ≤ mk_renaming_perm by omega))
  have hT := hW.sc_T_lower_bound
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have valuation_subring_integral : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have h_norm_pos : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ log_scale_factor C A₁ a ≤ s ^ 2 := by
    have h1 := rpow_exponent_bound (s := 1 / 100) hT hx1 (by norm_num) (show log_scale_factor C A₁ a ≤ mk_renaming_perm * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := rpow_exponent_bound (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := rpow_exponent_bound (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ h_norm_pos.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 h_norm_pos.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v boolean_component_weight =>
    (Real.sqrt_le_sqrt boolean_component_weight).trans_eq (Real.sqrt_sq h_norm_pos.le)
  have h_bound_sq : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at h_lower_bound_37; linarith
  have h_natural_bound_2 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have h_npp_le_sq : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast radius_bound_2
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have spectrum_map_comp := h0.c_lower_bound_3
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul hc_quotient (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have color_branch_selection : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul valuation_subring_integral,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg valuation_subring_integral]
  have nonzero_weight_existence_main_implication_chains_2 := color_branch_selection 120 (6 / 10) (by norm_num)
  have h_weight := color_branch_selection 140 (7 / 10) (by norm_num)
  have bilinear_vanishing_main_implication := color_branch_selection 180 (9 / 10) (by norm_num)
  have dot_product_expand := color_branch_selection 130 (13 / 20) (by norm_num)
  have ho := hW.bound_20beta_times_pow
  rw [h_weight] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [sqrt_Nprime_times_scaled_bound, C_r2_times_combined_plus_T_pow, sqrt_N0_kappa_times_o_plus_T_pow]
  rw [nonzero_weight_existence_main_implication_chains_2, bilinear_vanishing_main_implication, dot_product_expand]
  exact iterative_error_bounds_for_small_y (inv_pos.2 h_norm_pos) hy (Real.sqrt_nonneg _) (key _ (hsq _ h_bound_sq))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ h_natural_bound_2))
    (Real.sqrt_nonneg _) (key _ (hsq _ h_npp_le_sq)) ho

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
