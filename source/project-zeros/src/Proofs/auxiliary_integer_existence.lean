module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.weight_predicate_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.auxiliary_integer_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def auxiliary_existence_proposition : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {q₁ select_dimension q₂ : ℕ} [NeZero q₁] [NeZero select_dimension] [NeZero q₂],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ select_dimension → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q integral_fixed_point_structure : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < integral_fixed_point_structure ∧
      4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * select_dimension ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      h_real_value ≤ Real.log integral_fixed_point_structure ∧ Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log integral_fixed_point_structure ≤ US ∧
      2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log select_dimension ∧ h_real_value ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_real_value ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero integral_fixed_point_structure], Nonempty (∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))

private theorem power_le_exp_log_bound {T Θ : ℝ} (hT : 1 ≤ T) (h_log_abs_norm : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_log_abs_norm k.cast_nonneg)

private theorem nat_ceil_exp_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem ten_Y_n_T2_le_tau_Q {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (h_log_abs_norm : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (h_le_4 : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (hensel_iteration_witness : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have l_pos : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans l_pos h_log_abs_norm
  have hT' := power_le_exp_log_bound hT h_log_abs_norm 2
  have eval_sum_result : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh h_le_4
  have h_log_height_nonneg_2 : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ h_log_height_nonneg_2

private theorem four_pow_k_le_exp_2k (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem four_pow_rprime_T10_Q_le_exp_8u {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (h_log_abs_norm : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hensel_iteration_witness : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (h_log_height_nonneg_2 : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := four_pow_k_le_exp_2k r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := power_le_exp_log_bound hT h_log_abs_norm 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem h_T2_Q_le_exp_6u {T u Θ h Q : ℝ} (hT : 1 ≤ T) (h_log_abs_norm : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hensel_iteration_witness : 100 * Θ ≤ u) (h_le_4 : h ≤ Real.exp u) (h_log_height_nonneg_2 : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := power_le_exp_log_bound hT h_log_abs_norm 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem existence_auxiliary_integers {T u Θ h τ Y z U US h_real_value zc C' : ℝ} {n r' q₁ select_dimension q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (hensel_iteration_witness : 100 * Θ ≤ u) (h_log_abs_norm : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (h_w_le_u : h_real_value ≤ u) (h_ratio_eq_lam : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (eta_in_interval : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (q_lam_sq_nonneg : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * select_dimension ≤ q₁) (h_q2_bound_2 : (q₂ : ℝ) * T ^ 10 ≤ select_dimension)
    (zc_le_log_q : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (h_log_q1_le_z : Real.log q₁ ≤ z) :
    ∃ Q₂ Q integral_fixed_point_structure : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < integral_fixed_point_structure ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ integral_fixed_point_structure ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * select_dimension ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      h_real_value ≤ Real.log integral_fixed_point_structure ∧ Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log T ≤ US ∧ Real.log integral_fixed_point_structure ≤ US ∧
      2 * Real.log integral_fixed_point_structure ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log select_dimension ∧ h_real_value ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_real_value ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have l_pos : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_q1_ge_one_2 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have norm_nonneg_z : 0 ≤ z := le_trans (Real.log_nonneg h_q1_ge_one_2) h_log_q1_le_z
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans norm_nonneg_z hz
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have height_upper_bound_2 : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h_dim_nonneg : (0 : ℝ) ≤ select_dimension := Nat.cast_nonneg _
  have h_dim_le_q1 : (select_dimension : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left h_dim_nonneg height_upper_bound_2) q_lam_sq_nonneg
  have h_q_exp_bound : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr h_log_q1_le_z
  have q2_ge_one_2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_q2_le_dim : (q₂ : ℝ) ≤ select_dimension := le_trans (le_mul_of_one_le_right (by linarith) t_plus_s1_ne) h_q2_bound_2
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have h_le_4 : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ h_ratio_eq_lam
  obtain ⟨h_q2_pos, q_two_exists, q2_exists, h_ceil_exp_bound, h_ceil_exp_bound_2⟩ := nat_ceil_exp_bounds (x := 3 * u) (by linarith)
  obtain ⟨h_log_height_nonneg_2, hq_bound, h_log_bound_24, h_ceil_bound_5, h_ceil_exp_bounds⟩ := nat_ceil_exp_bounds (x := 6 * u) (by linarith)
  obtain ⟨h_poly_coeff_nonneg, h_ceil_bound_4, h_ceil_exp, ceil_exp_bound, ceil_exp_bound_3⟩ := nat_ceil_exp_bounds (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have h_u_sq_le_us : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, h_q2_pos, h_log_height_nonneg_2, h_poly_coeff_nonneg, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (four_pow_rprime_T10_Q_le_exp_8u hT h_log_abs_norm hu hensel_iteration_witness hr' (Nat.cast_nonneg _) h_log_bound_24) h_ceil_bound_4
  · exact le_trans (h_T2_Q_le_exp_6u hT h_log_abs_norm hu hensel_iteration_witness h_le_4 (Nat.cast_nonneg _) q2_exists) hq_bound
  · have h_analyticity_2 : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (select_dimension : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans h_dim_le_q1 h_q_exp_bound
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := hq_bound
  · have h_scaled_pow_le : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) hq_bound
    exact ten_Y_n_T2_le_tau_Q hT h_log_abs_norm hY hh h_le_4 hτ hu hensel_iteration_witness h_scaled_pow_le
  · exact ten_Y_n_T2_le_tau_Q hT h_log_abs_norm hY hh h_le_4 hτ hu hensel_iteration_witness q_two_exists
  · linarith
  · have h_pow_ineq_13 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← eta_in_interval]
    linarith
  · exact le_trans zc_le_log_q (Real.log_le_log (by linarith) h_q2_le_dim)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans h_q2_le_dim h_dim_le_q1)) h_log_q1_le_z
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ select_dimension := h_q2_bound_2
      _ ≤ Real.exp z := le_trans h_dim_le_q1 h_q_exp_bound
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := q_two_exists

theorem holds_auxiliary_integer_existence : auxiliary_existence_proposition := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc q₁ select_dimension q₂ _ _ _ hN hR q_lam_sq_nonneg h_q2_bound_2 term_bhhild zc_le_log_q h_log_q1_le_z
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := hR.env.base_log_T_leq_log_hT
  have h_log_lower_bound_3 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := le_trans h_log_lower_bound_3 h_log_abs_norm
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with h_u_exists_2
  have theta_pow_four_pos : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.theta_power_bound_5
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have mf_height_exponent_bound : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have theta_le_theta_sq : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg h_cast_nonneg_4 (sub_nonneg.mpr h_theta_ge_100)]
  have h_pow_le_pow_56 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have eta_in_interval : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have h_witness_62 : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have nonvanishing_log_representation : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.t_upper_bound
    have l_pos : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.base_log_h_leq_log_hT]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.n_at_least_one; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.h_log_bound_137
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.U_at_least_100
  have h_w_le_u : h_real_value ≤ u := le_trans hR.theta_sq_bound_3 (by linarith)
  obtain ⟨Q₂, Q, integral_fixed_point_structure, hQ₂, hQ, bounded_section_degree, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_6⟩ :=
    existence_auxiliary_integers (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') analytic_approx (by linarith) (by nlinarith) h_log_abs_norm hR.ceiling_step_bound hR.kappa_z_bound h_w_le_u
      (le_trans hR.base_log_h_leq_log_hT (by rw [h_u_exists_2])) height_bound_with_discriminant_height_and_lattice_definitions hR.env.h_inv_le_tau hY hC hU hR.u_upper_bound eta_in_interval
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) q_lam_sq_nonneg h_q2_bound_2 zc_le_log_q (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) h_log_q1_le_z
  refine ⟨Q₂, Q, integral_fixed_point_structure, hQ₂, hQ, bounded_section_degree, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_6, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.theorem_sieve_with_prime_q0 (compute_weighted_sum (β := β) h η k₀ x)
    (predicate_preservation_via_alternate_construction hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 integral_fixed_point_structure reduction_coordinate_height_dichotomy z_sub_x_ne_zero)⟩

end spectral_character_approximation.main_sieve_estimate.auxiliary_integer_existence
