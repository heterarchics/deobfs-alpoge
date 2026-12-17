module
public import Proofs.nested_bound_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

set_option maxHeartbeats 800000 in
theorem asymptotic_parameter_existence : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (1 ≤ x) ∧
      (100 ≤ T) ∧
      (1 ≤ h) ∧
      (c * Real.log (h * T) ≤ n / 100) ∧
      (c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20) ∧
      (1 ≤ r) ∧
      (r < m) ∧
      (cp * m ≤ 3 * r) ∧
      (m ≤ n) ∧
      (x ^ (-A₁) ≤ 1 / 10) ∧
      (κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊) ∧
      (k₀ ≤ 0) ∧
      (1 ≤ N₀) ∧
      (ρ ≤ hp_decomp) ∧
      (ε ≤ 1 / 4) ∧
      (o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U) ∧
      (U ≤ T ^ (1 / 1000 : ℝ) / 2) ∧
      (C * ε + power_exponent_neg_one_third_pow_nine T ≤ 1) ∧
      ((120 : ℝ) ≤ T ^ (1 / 100 : ℝ)) ∧
      (C ^ 2 * (r + 1) ≤ galois_orbit_finiteness_2 * r) ∧
      (C * Real.sqrt (r + 1) * Real.log T ≤ x) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, ?_⟩
  intro mk_renaming_perm h_aeval_eq_submodule B
  have e1 : ∀ᶠ T : ℝ in Filter.atTop, (120 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 120
  have e2 : ∀ᶠ T : ℝ in Filter.atTop, power_exponent_neg_one_third_pow_nine T < 1 / 2 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 3) ^ 9)).eventually
      (gt_mem_nhds (by norm_num))
  have eval_rename_sum_inr_eq_aeval_map : ∀ᶠ T : ℝ in Filter.atTop, (c : ℝ) * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).const_mul_left
      (c : ℝ)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with T hT h1
    simp only [Real.norm_eq_abs] at hT
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hT
    linarith [le_abs_self ((c : ℝ) * Real.log T)]
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (100 : ℝ)).and (e1.and (e2.and eval_rename_sum_inr_eq_aeval_map)))
  by_cases hpos : 0 < ϑ ∧ 0 < cp
  swap
  · refine ⟨0, ?_⟩
    intro x _ η n m L side h0
    exact absurd ⟨h0.theta_pos_4, h0.cp_pos⟩ hpos
  obtain ⟨h_threshold_pos, hcp⟩ := hpos
  have exists_weight_one : ∀ᶠ x : ℝ in Filter.atTop, (c : ℝ) * (|B| * Real.log x) ≤ x ^ ϑ / 100 := by
    have hb := ((isLittleO_log_rpow_atTop h_threshold_pos).const_mul_left ((c : ℝ) * |B|)).bound
      (by norm_num : (0 : ℝ) < 1 / 100)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith [le_abs_self ((c : ℝ) * |B| * Real.log x)]
  have cayley_transform_exponential : ∀ᶠ x : ℝ in Filter.atTop, C * (|B| * Real.log x) ≤ Real.sqrt x := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
      (C * |B|)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [Real.sqrt_eq_rpow]
    linarith [le_abs_self (C * |B| * Real.log x)]
  have ex_neg_mul_ex_eq_one : ∀ᶠ x : ℝ in Filter.atTop, (6 : ℝ) ≤ cp * (cp * x ^ ϑ) :=
    (((tendsto_rpow_atTop h_threshold_pos).const_mul_atTop hcp).const_mul_atTop hcp).eventually_ge_atTop 6
  have exp_sum_rearrangement : ∀ᶠ x : ℝ in Filter.atTop, 2 * C + 2 ≤ x ^ ϑ :=
    (tendsto_rpow_atTop h_threshold_pos).eventually_ge_atTop (2 * C + 2)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (exists_weight_one.and (cayley_transform_exponential.and (ex_neg_mul_ex_eq_one.and (exp_sum_rearrangement.and (Filter.eventually_ge_atTop (max T₀ 10))))))
  refine ⟨x₁, ?_⟩
  intro x hx η n m L side h0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param hW
    T h Y E ρ o ε U δ hH
  obtain ⟨f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex⟩ := hx₁ x hx
  have hx1 : 1 ≤ x := h0.h_x_at_least_one
  have hx0 : 0 < x := by linarith
  have height_bounds_5 : 10 ≤ x := (le_max_right _ _).trans pair_five_eq_ex
  have hC : 1 ≤ C := h0.c_lower_bound_3
  have h_one_le_index : 1 ≤ mk_renaming_perm := h_aeval_eq_submodule
  have h_prod_ne_zero : x ≤ T := by
    have : x ≤ x ^ mk_renaming_perm := by
      first
        | exact le_self_pow₀ hx1 (by omega)
        | exact le_self_pow hx1 (by omega)
    exact this.trans hH.sc_T_lower_bound
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := hT₀ T (((le_max_left _ _).trans pair_five_eq_ex).trans h_prod_ne_zero)
  have analytic_approx : 1 ≤ T := by linarith
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hH.t_pow_le_h
  have h_height_bound_23 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_mem_t : 1 ≤ h * T := by nlinarith
  have log_nonneg_12 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_mem_t
  have h_log_bound_51 : Real.log (h * T) ≤ |B| * Real.log x := by
    have h1 := hH.log_threshold_bound_2
    have h_mem_ideal_2 : (1 : ℝ) ≤ mk_renaming_perm := by exact_mod_cast h_one_le_index
    nlinarith [mul_nonneg (sub_nonneg.2 h_mem_ideal_2) log_nonneg_12,
      mul_le_mul_of_nonneg_right (le_abs_self B) h_height_bound_23]
  have h_u_exists : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h_lt_ne_zero : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have hn : x ^ ϑ ≤ n := h0.h_threshold_8
  have hn2 : 2 * C + 2 ≤ (n : ℝ) := pair_four_eq_and.trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.m_leq_D_n
  have h_cp_le_one : cp ≤ 1 :=
    le_of_mul_le_mul_right (by linarith [h0.m_ge] : cp * n ≤ 1 * n) hnpos
  have h_cp_n_le_m : 6 ≤ cp * m := by
    have h1 : cp * x ^ ϑ ≤ m :=
      (mul_le_mul_of_nonneg_left hn hcp.le).trans h0.m_ge
    exact swap_first_second_components.trans (mul_le_mul_of_nonneg_left h1 hcp.le)
  have h_one_le_pow_30 : (6 : ℝ) ≤ m := by nlinarith
  have h_cubic_identity_2 : 3 ≤ r := by
    rw [hW.r_eq]
    apply Nat.le_floor
    push_cast
    linarith
  have h_w_lt_n : (3 : ℝ) ≤ r := by exact_mod_cast h_cubic_identity_2
  have r_le_bound : (r : ℝ) ≤ cp * m / 2 := by
    rw [hW.r_eq]
    exact Nat.floor_le (by linarith)
  have h_lt_floor : cp * m / 2 < (r : ℝ) + 1 := by
    rw [hW.r_eq]
    exact Nat.lt_floor_add_one _
  have h_intro_32 : (r : ℝ) < m := by nlinarith
  have hrm : r < m := by exact_mod_cast h_intro_32
  have r_plus_one_le_x : (r : ℝ) + 1 ≤ x := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
    have h2 : x ^ (0.95 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    push_cast at h1
    linarith [h0.n_le_two_en]
  have hxA : x ^ (-A₁) ≤ 1 / 10 := by
    rw [Real.rpow_neg hx0.le]
    have h1 : (10 : ℝ) ≤ x ^ A₁ := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [h0.a1_lower_bound] : (1 : ℝ) ≤ A₁)
      rw [Real.rpow_one] at this
      linarith
    rw [one_div]
    first
      | exact inv_anti₀ (by norm_num) h1
      | exact term_doltss (by norm_num) h1
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h0.eta_lower_bound_2
  have hnn : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hnpos.le, Real.rpow_two]
  have hε2 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h1 := hH.epsilon_upper_bound_one_over_hundred
    rw [hnn] at h1
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h2C : 2 * C ≤ (n : ℝ) ^ 2 := by nlinarith
  have c_plus_eps_pos : C * ε ≤ 1 / 2 := by
    have h1 : C * (2 * (C * ε)) ≤ C * 1 :=
      calc C * (2 * (C * ε)) = (C * ε) * (2 * C) := by ring
        _ ≤ (C * ε) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2C (mul_nonneg (by linarith) hH.epsilon_nonneg)
        _ = C * (ε * (n : ℝ) ^ 2) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hε2 (by linarith)
    have := le_of_mul_le_mul_left h1 (by linarith)
    linarith
  refine ⟨hx1, t1, norm_le_one_2, ?_, symplectic_action_implies_matrix_en, by omega, hrm, by linarith, h0.m_leq_D_n, hxA, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hH.upper_monotone_in_level, by linarith, t2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h_log_bound_51 (Nat.cast_nonneg c)
    linarith
  · rw [hW.kappa_threshold]
    rfl
  · rw [hW.k₀_eq]
    have hq : Real.log (x ^ (-A₁)) / η ≤ 0 := by
      have hl : Real.log (x ^ (-A₁)) ≤ 0 :=
        Real.log_nonpos (Real.rpow_nonneg hx0.le _) (by linarith)
      rw [div_le_iff₀ hη]
      linarith
    have : ⌊Real.log (x ^ (-A₁)) / η⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · rw [hW.n_zero_product]
    have hp : (0 : ℝ) < power_with_clamped_exponent a x ^ 25 := pow_pos (Real.rpow_pos_of_pos hx0 _) 25
    have := Nat.ceil_pos.mpr hp
    unfold power_25_ceil
    omega
  · rw [hW.clamped_exp_eq]
    unfold power_with_clamped_exponent max_a_four_plus_two
    exact hH.h_degree_bound_25.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left a 4]))
  · have h4 : (4 : ℝ) ≤ n := by linarith
    have pow_k_eq_16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 :=
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
    linarith [mul_le_mul_of_nonneg_left pow_k_eq_16 hH.epsilon_nonneg]
  · exact hH.bound_20beta_times_pow.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  · linarith [hH.U_at_least_100, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (1 / 1000 : ℝ)]
  · have hCf : 100 * C ^ 4 ≤ galois_orbit_finiteness_2 := by
      rw [hW.poly_degree_eq]
      unfold polynomial_logarithmic_cost_expression
      have h1 : 0 ≤ 1 / cp := by positivity
      have h2 : (0 : ℝ) ≤ (four_element_fin_vector C : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 100 * C ^ 4) h1]
    have nonarch_absval_prop : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    have hr0 : (0 : ℝ) ≤ r := by linarith
    linarith [mul_le_mul_of_nonneg_right hCf hr0, mul_le_mul_of_nonneg_right nonarch_absval_prop hr0,
      mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r) (sq_nonneg C),
      mul_nonneg (sq_nonneg C) hr0, mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ C) 4) hr0]
  · have hs : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt r_plus_one_le_x
    have h_span_ideal : C * Real.log T ≤ Real.sqrt x :=
      (mul_le_mul_of_nonneg_left (h_u_exists.trans h_log_bound_51) (by linarith)).trans f2
    calc C * Real.sqrt ((r : ℝ) + 1) * Real.log T
        = Real.sqrt ((r : ℝ) + 1) * (C * Real.log T) := by ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul hs h_span_ideal (mul_nonneg (by linarith) h_lt_ne_zero) (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx0.le

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
