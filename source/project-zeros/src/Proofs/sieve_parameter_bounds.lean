module
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.approximate_linear_combination
public import Proofs.error_amplification_sieve
public import Proofs.error_bound_adjustment
public import Proofs.telescoping_sum_decomposition
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem sieve_parameter_context.sieve_context_lower_bounds (sc : sieve_parameter_context) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra kernel_nonzero_2
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [Finset.not_nonempty_iff_eq_empty.1 kernel_nonzero_2, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.prime_lower_bound_2 P hP) (sc.scaled_component_has P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.log_bound_34
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem nonempty_under_growth {C : ℕ} (hC : ∀ (w : main_construction_data_additive_combinatorics_sieve) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : prime_weight_structure) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.bounded_support_step (lam ^ C) Y → ω.frame_prop_condition Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.approximation_structure_field_sieve_construction ω q n (sigma_reindexed_sum j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (hW : integral_section_main c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (h_q_exists_3 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.approximation_structure_field_sieve_construction sc.ω q sc.n (sigma_reindexed_sum (j + 1) (g.pairing_map i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, k_eta_bound_2, hβ, hlo, hΛ, -, volume_real_thin_eq, -⟩ := hW
  obtain ⟨h7, h_extra_bound_2, norm_eq_self_2⟩ := sc.sieve_context_lower_bounds
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have beta_ne_zero := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have h_witness_62 : C ≤ c := by nlinarith
  have h_det_ne_zero_3 : k * C ≤ c := by omega
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hβ
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with is_homogeneous
  have sigmoid_lt_one_x : g.β ≤ lam := le_mul_of_one_le_right beta_ne_zero.le (Real.one_le_exp (by positivity))
  have h_lam_bound : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) k_eta_bound_2) beta_ne_zero.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ analytic_approx (by omega))
  have h_pow_le_lam : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ analytic_approx h_det_ne_zero_3) (le_trans hβ sigmoid_lt_one_x)
  have h_norm_ne_zero_3 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_lam_bound C) (pow_le_pow_right₀ beta_in_t h_witness_62)
  have exp_nilpotent_intertiner : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.eta_bound_7])
    have h2 := g.eta_bound_7
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [is_homogeneous, mul_assoc, ← Real.exp_add]; ring_nf
  have h_lam_nonneg : 0 < lam := by positivity
  have h_log_abs_norm : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    nlinarith [sc.log_bound_34]
  have J := hC w (sc.T ^ k) iterated_tower_bounds_2 sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans norm_eq_self_2 (le_self_pow₀ analytic_approx (by omega))) j.2 h_pow_le_lam (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_lam_nonneg (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_norm_ne_zero_3 hlo) (sc.scaled_component_has P hP).1, (sc.scaled_component_has P hP).2⟩)
    (fun P hP => ⟨(volume_real_thin_eq P hP).1, le_trans (volume_real_thin_eq P hP).2 (by
      have log_height_nonneg : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ log_height_nonneg
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_det_ne_zero_3)
      linarith)⟩)
    (le_trans h_log_abs_norm (le_self_pow₀ analytic_approx (by omega)))
    (le_trans h_norm_ne_zero_3 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_norm_ne_zero_3 (by positivity)) hq)
    (le_trans h_q_exists_3 (Real.exp_le_exp.2 (le_self_pow₀ analytic_approx (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J le_rfl (mul_le_mul_of_nonneg_right h_lam_bound (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem four_inequalities_bound {T X R₀ β theta_shifted_by_characteristic K n : ℝ} (hT : 100 ≤ T) (hX : theta_shifted_by_characteristic * T ^ 3 = X) (h_continuous_3 : 1 ≤ theta_shifted_by_characteristic) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + theta_shifted_by_characteristic⁻¹ / 10 ≤ 7 / 10 * theta_shifted_by_characteristic⁻¹ ∧
    (K * n + 1) * X⁻¹ + theta_shifted_by_characteristic⁻¹ / 10 ≤ theta_shifted_by_characteristic⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have h_log_height_nonneg_4 : 0 < X := by rw [← hX]; positivity
  have h_not_in_ideal_3 : X⁻¹ = theta_shifted_by_characteristic⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * theta_shifted_by_characteristic⁻¹ := by
    rw [h_not_in_ideal_3]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (theta_shifted_by_characteristic⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * theta_shifted_by_characteristic⁻¹ := by ring
      _ ≤ 1 / 50 * theta_shifted_by_characteristic⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have nonvanishing_log_representation : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have aw_sq_bound : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have valuation_compat : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ analytic_approx (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 valuation_compat (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have a_le_t_minus_invR_times_J_with_Q : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have eval_rename_sum_inr_eq_aeval_map : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < theta_shifted_by_characteristic⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < theta_shifted_by_characteristic⁻¹ := by positivity
    nlinarith

theorem upper_bound_additive_combinatorics_sieve_2 {T theta_shifted_by_characteristic : ℝ} (hT : 100 ≤ T) (h_continuous_3 : 1 ≤ theta_shifted_by_characteristic) :
    4 * sqrt_three_tau_power_plus_tau_h (2 * (theta_shifted_by_characteristic ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * theta_shifted_by_characteristic⁻¹ := by
  have hy0 : 0 < theta_shifted_by_characteristic⁻¹ := by positivity
  have hy1 : theta_shifted_by_characteristic⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_continuous_3
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hu_basis : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := theta_shifted_by_characteristic⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (theta_shifted_by_characteristic ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have h_y_in_ball : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have eta_in_interval : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with t_def
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have height_eq_one_when_in_ring : t ≤ 1 := by
    have choice_2_aI1_n1_le_k0_2T : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul h_y_in_ball eta_in_interval (by positivity) (by positivity)
    have choice_a_n1_bound : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [t_def]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge height_of_finite_family_nonneg height_eq_one_when_in_ring (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [t_def]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [t_def]; ring, hu_basis, mul_one]
  have opaque_X_property_from_group_data : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul h_y_in_ball hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold sqrt_three_tau_power_plus_tau_h
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem product_upper_bound_additive_combinatorics_sieve {T X R₀ β theta_shifted_by_characteristic N S B : ℝ} (hT : 100 ≤ T) (hX : theta_shifted_by_characteristic * T ^ 3 = X) (h_continuous_3 : 1 ≤ theta_shifted_by_characteristic) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (theta_shifted_by_characteristic⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_theta_shifted_le_x : theta_shifted_by_characteristic ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx)
  have log_height_division_bound : 8 * S * N ^ 3 * B / (theta_shifted_by_characteristic⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * theta_shifted_by_characteristic ^ 3) := by
    have : theta_shifted_by_characteristic ≠ 0 := by positivity
    field_simp; ring
  rw [log_height_division_bound]
  have h1 : 8 * S * N ^ 3 * B * (1000 * theta_shifted_by_characteristic ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have h_log_height_nonneg_4 : 0 ≤ X := by rw [← hX]; positivity
    have r_nonneg : 0 ≤ R₀ := by linarith
    have beta_ne_zero : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have h_log_height_nonneg_4 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end additive_combinatorics_sieve
