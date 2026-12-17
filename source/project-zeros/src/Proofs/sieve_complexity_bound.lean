module
public import Proofs.sieve_complexity_bounds
public import Proofs.weight_threshold_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix

set_option maxHeartbeats 800000 in
theorem main_complexity_bound_sieve_complexity_parameter_bounds_2 (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) * capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) ≤ 2 ^ G) ∧
    (total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) +
      weighted_entropy_sum_gap_condition_sieve_construction η m f m) + L.sum * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ)
      (Θ ^ (-c₁) / 4) (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + (70 + supported_by_K_only) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (nat_matrix_to_real + 30) * Real.log sc.T) + (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ total_weight_bound_gap_condition_sieve_construction h η m f e E) ∧
    (0 ≤ error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
      (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + (70 + supported_by_K_only) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (nat_matrix_to_real + 30) * Real.log sc.T) ∧
    (total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) +
      L.sum * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
        (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have h_ce_upper : 10 ^ 6 * (supported_by_K_only + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have h_100_le_pow9 : (10 : ℝ) ^ 9 ≤ Θ := F.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_100_le_pow9
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_t_pow_bound_4 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.sc_T_lower_bound
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_u_exists : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR h_log_nonneg_30) F.log_bound_4
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := F.theta_power_le_threshold 2 (by omega)
  have theta_plus_four_le : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_100_le_pow9 h_cast_nonneg_4.le
    linarith
  have h_scaled_bound_le_threshold : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have implies_chain_step : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have sc_le_cube : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 2) valuation_subring_integral.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.support_exponent_le_of_norm_le_pow.trans F.lattice_norm_exp_bound
  have omega1_relation : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_le_submodule : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.size_le_t_pow, F.m_lower_bound_3, mul_le_mul_of_nonneg_left h_defect_lower_bound omega1_relation]
  have h_m_le_theta : (m : ℝ) ≤ Θ := by
    have := F.polynomial_inequality_bound_bounded_growth_height_transcendence
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h_theta_inv_bound_2 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ h_cast_nonneg_4.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 h_cast_nonneg_4.le)
    linarith
  have eta_le_one : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.eta_bound_7]
  obtain ⟨h_comap_eq, hD0, hD', hw0, h_bound_74⟩ :=
    main_estimate_and_bounds height_bound_with_discriminant_height_and_lattice_definitions F.h_eta_pos_4 eta_le_one H.shift_join H.f_eval_valuation_le_one H.linear_log_cubic_bound F.threshold_bound_6 H.h_energy_nonneg H.E_le_of_singletons_le h_defect_lower_bound h_m_le_theta
  obtain ⟨hK0, h_finrank_le_2, cone_height_bound, -⟩ := main_inequality_abstract_sieve_complexity_parameter_bounds supported_by_K_only c₁ hc₁ c h_ce_upper F
  have h_log_height_nonneg_4 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) analytic_approx)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_wm_formula : weighted_entropy_sum_gap_condition_sieve_construction η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := h_bound_74 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have sl2_lower_nonzero : h * Real.log 2 * weighted_entropy_sum_gap_condition_sieve_construction η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right linear_le_tower (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
  have log_height_division_bound : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions omega1_relation) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul h_le_submodule mf_height_exponent_bound (by positivity) valuation_subring_integral.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 height_bound_with_discriminant_height_and_lattice_definitions
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (pow_nonneg valuation_subring_integral.le 3))
        (by have := mul_le_mul hh hh (by norm_num) height_bound_with_discriminant_height_and_lattice_definitions; linarith)
    linarith
  have h_card_bound_66 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions omega1_relation) (one_le_pow₀ h_defect_lower_bound)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.m_lower_bound_3])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul omega1_relation]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left linear_le_tower (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq h_cast_nonneg_4.le
  have h_log_two_le : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have h_poly_coeff_nonneg : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [h_log_two_le]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [h_log_two_le]; linarith)
      (by rw [h_log_two_le]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) h_cast_nonneg_4.le))
  have h_norm_convergence := mul_le_mul F.lattice_norm_exp_bound hA h_poly_coeff_nonneg (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 valuation_subring_integral.le
  have eval_nonzero : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have inverse_sq_eq : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, eval_nonzero, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have h_eigenvector_exists : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_t_pow_bound_4 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left h_eigenvector_exists hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have h_poly_comb_prop_2 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (sq_nonneg sc.T⁻¹)]
  have length_t_bound : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have h_unit_valuation : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have lam_ge_hundred : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right lam_ge_hundred (mul_nonneg h_cast_nonneg_4.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have h_matroid_closure_2 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right h_cast_nonneg_4.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.h_degree_bound_25 (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * supported_by_K_only + 10) := div_pos (by linarith) (pow_pos h_cast_nonneg_4 _)
  have t_pow_bound_2 : 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 30 * Θ ^ (4 * supported_by_K_only + 10) / h := by
    calc 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * supported_by_K_only + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.t_lower_bound
      _ = 30 * Θ ^ (4 * supported_by_K_only + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * supported_by_K_only + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have theta_pos_x : Θ ^ (4 * supported_by_K_only + 11) ≤ sc.T := F.theta_power_le_threshold _ (by omega)
    calc Θ ^ (4 * supported_by_K_only + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right theta_pos_x height_bound_with_discriminant_height_and_lattice_definitions
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left valuation_subring_integral.le (pow_pos valuation_subring_integral 3) implies_chain_step
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have h_theta_4 : Θ * (30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left t_pow_bound_2 h_cast_nonneg_4.le
    have a2 : Θ * (30 * Θ ^ (4 * supported_by_K_only + 10) / h) = 30 * (Θ ^ (4 * supported_by_K_only + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have height_of_finite_family_nonneg : 0 ≤ 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.lattice_norm_exp_bound (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) by positivity)
  have effective_transfer_hyp := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add h_cast_nonneg_4]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg h_cast_nonneg_4.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.epsilon_upper_bound_one_over_hundred
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h_defect_lower_bound)) (one_le_pow₀ h_defect_lower_bound)
  have from_membership : (1 : ℝ) ≤ (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := le_trans hX1 F.cur_k_pow_60_le_T
  have h_length_bound_2 : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 * Θ = Θ ^ (4 * supported_by_K_only + 21) := by ring
    have h1 : Θ ^ (4 * supported_by_K_only + 21) ≤ sc.T := F.theta_power_le_threshold _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20)
    linarith [F.tail_span_le_full_span]
  have h_lambda_le_one : 0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := Real.log_nonneg from_membership
  have h_log_le_log_5 : Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) h_length_bound_2
  have hAU : (L.sum : ℝ) * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.lattice_norm_exp_bound (show 0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have two_pow_le_ack_three := mul_le_mul_of_nonneg_left h_log_le_log_5 h_cast_nonneg_4.le
    have pow_four_le_two_pow := mul_le_mul_of_nonneg_left h_u_exists h_cast_nonneg_4.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.theta_power_le_threshold 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg h_cast_nonneg_4.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul h_cast_nonneg_4.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have h_rpow_nonneg_2 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have theta_pow_bound_4 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg h_cast_nonneg_4.le 4)]
  have h_theta_bound_6 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have theta_pow_four : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ 4 by norm_num)
  have theta_sq_le_cube : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have six_theta_le_theta_sq : 6 * Θ ≤ Θ ^ 2 := by linarith
  have h_theta_cube_nonneg : 0 ≤ Θ ^ 3 := pow_nonneg h_cast_nonneg_4.le 3
  have hU := H.U_at_least_100
  have linear_scaled := mul_le_mul_of_nonneg_left linear_le_tower (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have h_seven_ne_zero : ((70 : ℝ) + supported_by_K_only) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + supported_by_K_only ≤ c by omega)) h_log_nonneg_30) F.log_bound_4
  have h_log_bound_3 : ((nat_matrix_to_real : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show nat_matrix_to_real + 30 ≤ c by omega)) h_log_nonneg_30) F.log_bound_4
  have h_self_pow : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) h_log_nonneg_30) F.log_bound_4
  have hlo := H.lo_le
  have h_lo_nonneg_2 : 0 ≤ lo := le_trans H.zc_nonneg H.n_lq_plus_cw_le_3nY
  have h_o_nonneg : 0 ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have hG : 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) * capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) ≤ 2 ^ G := by
    have transition_matrix_existence : (0 : ℝ) < (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := by linarith
    calc 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) * capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) ≤ 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) * (2 ^ G / (2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold capped_dyadic_ratio; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, h_log_height_nonneg_4, h_poly_coeff_nonneg, hy0, by positivity, by positivity, ?_, h_o_nonneg,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg h_cast_nonneg_4.le 4) supported_by_K_only)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.h_eta_pos_4.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) h_o_nonneg)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + supported_by_K_only by positivity) h_log_nonneg_30
    have := pow_nonneg h_cast_nonneg_4.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ nat_matrix_to_real + 30 by positivity) h_log_nonneg_30
    linarith
  · linarith [mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions omega1_relation]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.threshold_bound_6 s hs
      have := mul_le_mul_of_nonneg_left linear_le_tower (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
