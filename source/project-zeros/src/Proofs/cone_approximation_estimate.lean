module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

theorem existence_of_constant_for_main_estimate_cone_approximation_and_weight_bounds : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ceiling_step_count β r < (P : ℕ) ∧ 3 * scaled_height h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ open_interval_one_to_p (P : ℕ)) ∧
      Real.exp (log_two_over_eta_ceil η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) * Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤
        zmod_equidistribution_main.sieve_decay_power sc 1 * (3 * scaled_height h * total_step_count β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc hN hR P hP
  have hE := hR.env
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.beta_pos_x
  have h_nonneg_7 : 0 < h := hN.h_pos
  have hη := hN.h_eta_pos_4
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.beta_bound_4]
    linarith [hR.inv_beta_le_theta]
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := (le_self_pow₀ h_defect_lower_bound (by norm_num : (10 : ℕ) ≠ 0)).trans hE.theta_power_bound_5
  have height_product_bound : sc.T ^ 10 ≤ h := hE.t_upper_bound
  have h_exact_normal : sc.T ≤ h := (le_self_pow₀ analytic_approx (by norm_num : (10 : ℕ) ≠ 0)).trans height_product_bound
  have one_le_ht : 1 ≤ h * sc.T := by nlinarith
  have h_obtain_4 : h * sc.T ≤ sc.lo := (le_self_pow₀ one_le_ht (by norm_num : (10 : ℕ) ≠ 0)).trans hE.lower_endpoint_bound
  have lam_ge_hundred : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left h_sc_lower_bound h_nonneg_7.le
  have h_lo_le_p : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.scaled_component_has P hP).1
    exact_mod_cast this
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.scaled_component_has P hP).2
    exact_mod_cast this
  have h_times_100_le_p : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have h_idempotent : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_e_le_t : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := h_idempotent.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.exp_neg_keta_le_three_pow.trans h_scaled_bound_le_threshold) hEpos.le
  have iterated_tower_bounds_2 : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ analytic_approx (show 2 ≤ 10 by norm_num)
    nlinarith
  have ideal_restriction_norm_bound : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left h_e_le_t h_t_pos_2.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 hEpos.le
  have log_witness_bound : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 h_diag
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.h_log_bound_137
  refine ⟨?_, ?_, by linarith, ?_, ?_, log_witness_bound, ?_⟩
  · have : ((ceiling_step_count β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.ceiling_step_bound]
    exact_mod_cast this
  · unfold scaled_height
    linarith
  · intro μ h1 h2
    rw [w.rational_linear_map_integrality.1]
    exact ⟨by linarith, by linarith⟩
  · have h_theta_bound_12 : η ≤ 1 / 2000 := by linarith [hN.eta_bound_7, hN.beta_bound_4]
    have hk : ((log_two_over_eta_ceil η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold log_two_over_eta_ceil
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have exp_nilpotent_intertiner : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((log_two_over_eta_ceil η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have ceiling_le_sc_t : ((ceiling_step_count β r : ℕ) : ℝ) ≤ sc.T := hR.ceiling_step_bound.trans h_scaled_bound_le_threshold
    have h_triple_2 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have log_bound_27 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := log_witness_bound.trans h_scaled_bound_le_threshold
    have h_sum_bound_3 : log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n =
          (((ceiling_step_count β r : ℕ) : ℝ) + 1) * ((ceiling_step_count β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold log_bound_expression_lattice_approximation_constructions
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((ceiling_step_count β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((ceiling_step_count β r : ℕ) : ℝ) + 1) * ((ceiling_step_count β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((ceiling_step_count β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((ceiling_step_count β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 ceiling_le_sc_t 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA log_bound_27 h_triple_2 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos h_t_pos_2 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt h_sum_bound_3
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (integral_section_main Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) * Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) * Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have weight_product_bound : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have rho_cont_diff : (1 : ℝ) ≤ ((total_step_count β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.h_r_ge_one_2
      unfold total_step_count
      push_cast
      linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]
    have reduction_coordinate_height_dichotomy : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ analytic_approx (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have h_t4_bound : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := height_product_bound
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h_t_pos_2]
      nlinarith
    have hA : 4 * h ≤ 3 * scaled_height h * ((total_step_count β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((total_step_count β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left rho_cont_diff h_nonneg_7.le
      unfold scaled_height
      nlinarith
    have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_nonneg h_t_pos_2.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * (3 * scaled_height h * ((total_step_count β r : ℕ) : ℝ)) :=
        mul_le_mul weight_product_bound hA (by linarith) h_kronecker

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
