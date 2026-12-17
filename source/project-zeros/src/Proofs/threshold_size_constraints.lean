module
public import Proofs.nested_bound_construction
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

set_option maxHeartbeats 800000 in
theorem existence_of_threshold_with_size_constraints : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + subgroup_exists ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + subgroup_exists ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := construction_combined_bounds C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * log_scale_factor C A₁ a⌉₊, fun mk_renaming_perm h_aeval_eq_submodule B => ⟨max x₀ 100, fun x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h_cast_left, h_cs_plus_le_theta, -, h_natural_bound, -, hN', big_ineq_result, hM, depth_bound_hypothesis, hn1, -, -, h_m_le_n_3, hc_quotient, h_last_component_22⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ log_scale_factor C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 big_ineq_result
  have beta_t_bound : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.h_x_at_least_one
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have h_times_100_le_p : (100 : ℝ) ≤ P := beta_t_bound.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have h_degree_bound_13 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    h_times_100_le_p.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have analytic_approx : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hW.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  have wronskian_vanishing_membership : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * log_scale_factor C A₁ a ≤ (mk_renaming_perm : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * log_scale_factor C A₁ a ≤ mk_renaming_perm :=
        (Nat.le_ceil _).trans (by exact_mod_cast h_aeval_eq_submodule)
      linarith
    have house_pow_le_pow_house := rpow_exponent_bound hW.sc_T_lower_bound hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert house_pow_le_pow_house using 2
    push_cast
    ring
  have h_sc_lower_bound : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have iterated_tower_bounds_2 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have h_closed_ball_prop : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have p_pow10_le_t : P ^ 10 ≤ T := wronskian_vanishing_membership.trans hT
  have h_log_nonneg_59 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_nonneg_26 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have padic_val_ge_one : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.m_leq_D_n
  have hm : (m : ℝ) ≤ x := hmn.trans padic_val_ge_one
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have h_sqrt_log_nonneg : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_59.le
  have group_action_jet_smoothness : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_nonneg_26).trans depth_bound_hypothesis
  have valuation_compat_3 : (0 : ℝ) ≤ C := by linarith [h0.c_lower_bound_3]
  have h_intro_4 : C ≤ P := hc_quotient.trans hxP
  have h_n_le_p : (N' : ℝ) ≤ P := hN'.trans h5
  have n1_bound : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.theta_pos_4.le).trans h0.h_threshold_8
  have hE : E ≤ x ^ 3 := hW.E_le_of_singletons_le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) padic_val_ge_one 3)
  have valuation_nonneg : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_reduce_poly : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have h_pow_le_pow_41 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have z_sub_x_ne_zero : 8 * P ^ 5 ≤ P ^ 10 := by
    have h_rank_bound := h_degree_bound_13 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have h_c0_le_n : C * (N' : ℝ) ≤ P * P := mul_le_mul h_intro_4 h_n_le_p (Nat.cast_nonneg _) hP0
  have h_theta_cube_nonneg : 0 ≤ subgroup_exists := by linarith
  have h_rpow_nonneg_11 : 0 ≤ subgroup_exists ^ C := Real.rpow_nonneg h_theta_cube_nonneg C
  have lam_ge_hundred : 100 + subgroup_exists ^ C ≤ P + P := add_le_add h_times_100_le_p (h_cs_plus_le_theta.trans h5)
  have reduction_coordinate_height_dichotomy : C * N' * (100 + subgroup_exists ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + subgroup_exists ^ C) ≤ P * P * (P + P) :=
          mul_le_mul h_c0_le_n lam_ge_hundred (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have h_nonneg_product_2 : 0 ≤ C * (N' : ℝ) * (100 + subgroup_exists ^ C) :=
    mul_nonneg (mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h_cast_left.trans (h3.trans (h4.trans h5))).trans (h_closed_ball_prop.trans wronskian_vanishing_membership)
  · exact h_n_le_p.trans (h_closed_ball_prop.trans wronskian_vanishing_membership)
  · exact big_ineq_result.trans (h_closed_ball_prop.trans p_pow10_le_t)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm group_action_jet_smoothness h_sqrt_log_nonneg hx0
      linarith
    have cube_nonneg : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have opaque_X_property_from_group_data : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) cube_nonneg
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (h_pow_le_pow_41 3) (by norm_num)) cube_nonneg (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data height_bound_with_discriminant_height_and_lattice_definitions
      _ = h * T / 4 := by ring
  · have h_house_sum_bound : ε * n ≤ 1 := by
      have hε := hW.epsilon_upper_bound_one_over_hundred
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.epsilon_nonneg
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have zero_character_bounded_denominator : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.epsilon_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have pfaffian_as_determinant_of_submatrix : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h_sqrt_log_nonneg group_action_jet_smoothness 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul h_house_sum_bound pfaffian_as_determinant_of_submatrix (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have h_sq_le_3 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) padic_val_ge_one 2
    have h_nonneg_expr_2 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.h_energy_nonneg, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_m_le_n_3 valuation_compat_3
          _ = 4 * C / cp := by ring
          _ ≤ x := h_last_component_22
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc h_nonneg_expr_2).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm group_action_jet_smoothness h_sqrt_log_nonneg hx0
      linarith
    have complex_expr : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB h_poly_coeff_nonneg
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (h_pow_le_pow_41 4) (by norm_num)) (by positivity) hP0
      have main_theorem_chain_2_main_implication_chains : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [h_degree_bound_13 5 (by norm_num)]
      exact s1.trans (s2.trans main_theorem_chain_2_main_implication_chains)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left complex_expr height_bound_with_discriminant_height_and_lattice_definitions
  · have two_p_ne_zero : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [h_degree_bound_13 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact reduction_coordinate_height_dichotomy.trans (two_p_ne_zero.trans (wronskian_vanishing_membership.trans h_sc_lower_bound))
  · have h_theta : (300 : ℝ) ≤ P ^ 3 := by
      have h_g3_fixed := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_times_100_le_p 3
      norm_num at h_g3_fixed
      linarith
    have opaque_X_property_from_group_data : 10 * (C * N' * (100 + subgroup_exists ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + subgroup_exists ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + subgroup_exists ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul big_ineq_result opaque_X_property_from_group_data (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_degree_bound_13 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (wronskian_vanishing_membership.trans h_sc_lower_bound)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul big_ineq_result h_c0_le_n (mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 h_intro_4 valuation_compat_3 (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_degree_bound_13 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := wronskian_vanishing_membership.trans iterated_tower_bounds_2
    have h_one_le_t_pow_2 : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub valuation_subring_integral, Real.rpow_one]
    rw [h_one_le_t_pow_2]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum valuation_subring_integral.le

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
