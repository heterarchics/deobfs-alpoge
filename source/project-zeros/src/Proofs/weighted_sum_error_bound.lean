module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_error_bound_2

theorem weighted_sum_error_bound {ι : Type} (S : Finset ι) (wt char_coeff_map_range : ι → ℝ) {T β N z ε supported_by_K_only filtered_submodule_sequence E₀ h_nonneg_n_kappa : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (supported_by_k_3 : 1 ≤ supported_by_K_only) (c_lt_length : supported_by_K_only ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (h_factor_component : 1 ≤ h_nonneg_n_kappa) (norm_nonneg_z : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ p ∈ S, 0 ≤ char_coeff_map_range p)
    (h_nonneg_sqrt : 0 ≤ E₀) (h_disjoint_surj_4 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (h_nonneg_n_kappa * N)) (h_comap_ne_zero : 0 ≤ filtered_submodule_sequence)
    (h_const_apply : filtered_submodule_sequence ≤ ∑ p ∈ S, wt p * (min (char_coeff_map_range p) (β * T) * Real.sqrt (h_nonneg_n_kappa * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * filtered_submodule_sequence + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + 1 / T ^ 20) * Real.sqrt (h_nonneg_n_kappa * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * filtered_submodule_sequence ≤
      N * ∑ p ∈ S, wt p * (h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * Real.sqrt z + β / T ^ 3)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have spec_map_comp_eq : 0 ≤ supported_by_K_only := by linarith
  have weight_sq_le_t : supported_by_K_only ^ 2 ≤ T := (pow_le_pow_right₀ supported_by_k_3 (by norm_num : 2 ≤ 10)).trans c_lt_length
  have h_power_le_2 : supported_by_K_only ≤ T := by
    have : supported_by_K_only ≤ supported_by_K_only ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ h_nonneg_n_kappa * N := by nlinarith
  have norm_nonneg_inst : 0 ≤ h_nonneg_n_kappa * N := by linarith
  have imaginary_part_inequality : 1 ≤ Real.sqrt (h_nonneg_n_kappa * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have main_implication_one_holds_number_theoretic_transfer : Real.sqrt (h_nonneg_n_kappa * N) ^ 2 = h_nonneg_n_kappa * N := Real.sq_sqrt norm_nonneg_inst
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have h_mul_le_26 : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq valuation_subring_integral.le
  have hsq : Real.sqrt (h_nonneg_n_kappa * N * z) = Real.sqrt (h_nonneg_n_kappa * N) * Real.sqrt z := Real.sqrt_mul norm_nonneg_inst z
  rw [hsq] at h_const_apply
  rw [one_div]
  have factorial_degree_bound : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ analytic_approx hk
  have h_pow_bound_14 : 1 ≤ T ^ k := one_le_pow₀ analytic_approx
  have h_pow_le_pow_48 : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) factorial_degree_bound 5
  have pow_k5_le_pow_k20 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ h_pow_bound_14 (by norm_num)
  have h_im_pos : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) h_pow_le_pow_48
  have h_det_eq_5 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) pow_k5_le_pow_k20
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have h_delta_nonneg_3 : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (h_nonneg_n_kappa * N) with a_norm_sq
  set s := Real.sqrt z with h_s_def
  set u := (T ^ 20)⁻¹ with h_u_exists_2
  set F := ((T ^ k) ^ 5)⁻¹ with h_squared_norm_bound
  set δ := ((T ^ k) ^ 20)⁻¹ with h_delta_def
  have ha0 : 0 ≤ a := by linarith
  have one_minus_s_sq : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have reduction_coordinate_height_dichotomy : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right one_minus_s_sq reduction_coordinate_height_dichotomy
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F ≤ 430 * T * u := by
    have e1 : supported_by_K_only * δ ≤ T * u := mul_le_mul h_power_le_2 (h_det_eq_5.trans h_im_pos) h_delta_nonneg_3 valuation_subring_integral.le
    have e2 : supported_by_K_only ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right weight_sq_le_t hu0.le
    have eval_rename_sum_inr_eq_aeval_map : supported_by_K_only * F ≤ T * u := mul_le_mul h_power_le_2 h_im_pos hF0 valuation_subring_integral.le
    linarith
  have h_log_height_nonneg_4 : 0 ≤ 340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F := by
    have := mul_nonneg spec_map_comp_eq h_delta_nonneg_3
    have := mul_nonneg (sq_nonneg supported_by_K_only) hu0.le
    have := mul_nonneg spec_map_comp_eq hF0
    linarith
  have h_iterated_bound_3 : (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 5 ≤ 1 := by
    calc (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have h_poly_bound : (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 2 * T ^ 3
        = (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 5 := by ring
      _ ≤ 1 := h_iterated_bound_3
  have galois_root_ge_one : 30 * δ + 80 * supported_by_K_only ^ 2 * u * a + 310 * supported_by_K_only * δ + 10 * supported_by_K_only * E₀ ≤
      (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * a := by
    have r1 := mul_nonneg h_delta_nonneg_3 (sub_nonneg.2 supported_by_k_3)
    have r2 := mul_nonneg (mul_nonneg spec_map_comp_eq h_delta_nonneg_3) (sub_nonneg.2 imaginary_part_inequality)
    have real_inequality_convexity : supported_by_K_only * E₀ ≤ supported_by_K_only * (F * a) := mul_le_mul_of_nonneg_left h_disjoint_surj_4 spec_map_comp_eq
    nlinarith
  have log_height_bound : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ char_coeff_map_range p → m ≤ β * T →
      (30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 exponential_inverse_for_level_two
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * supported_by_K_only ^ 2 * ε * (h_nonneg_n_kappa * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) norm_nonneg_inst) hs0
    have valuation_subring_matrix_transfer : 80 * supported_by_K_only ^ 2 * ε * a * (m * (a * s)) ≤ N * h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s) := by
      calc 80 * supported_by_K_only ^ 2 * ε * a * (m * (a * s)) = (80 * supported_by_K_only ^ 2 * ε * (h_nonneg_n_kappa * N) * s) * m := by
            rw [← main_implication_one_holds_number_theoretic_transfer]; ring
        _ ≤ (80 * supported_by_K_only ^ 2 * ε * (h_nonneg_n_kappa * N) * s) * char_coeff_map_range p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s) := by ring
    have beta_in_t : 0 ≤ β * T := mul_nonneg hβ valuation_subring_integral.le
    have lie_adjoint_and_bilinear_forms : (30 * δ + 80 * supported_by_K_only ^ 2 * u * a + 310 * supported_by_K_only * δ + 10 * supported_by_K_only * E₀) * (m * (a * s)) ≤
        N * h_nonneg_n_kappa * (β / T ^ 3) := by
      calc (30 * δ + 80 * supported_by_K_only ^ 2 * u * a + 310 * supported_by_K_only * δ + 10 * supported_by_K_only * E₀) * (m * (a * s))
          ≤ ((340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right galois_root_ge_one hmas
        _ = (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * (h_nonneg_n_kappa * N) * (m * s) := by
            rw [← main_implication_one_holds_number_theoretic_transfer]; ring
        _ ≤ (340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * (h_nonneg_n_kappa * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul exponential_inverse_for_level_two h_mul_le_26 hs0 beta_in_t) (mul_nonneg h_log_height_nonneg_4 norm_nonneg_inst)
        _ = (h_nonneg_n_kappa * N * β) * ((340 * supported_by_K_only * δ + 80 * supported_by_K_only ^ 2 * u + 10 * supported_by_K_only * F) * T ^ 2) := by ring
        _ ≤ (h_nonneg_n_kappa * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left h_poly_bound (mul_nonneg norm_nonneg_inst hβ)
        _ = N * h_nonneg_n_kappa * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * supported_by_K_only ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * supported_by_K_only ^ 2 * u * a + 310 * supported_by_K_only * δ + 10 * supported_by_K_only * E₀) * (m * (a * s)) := by ring
      _ ≤ N * h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s) + N * h_nonneg_n_kappa * (β / T ^ 3) := add_le_add valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms
      _ = N * (h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s + β / T ^ 3)) := by ring
  have valuation_compat_3 : 0 ≤ 30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg spec_map_comp_eq (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) spec_map_comp_eq) h2
    linarith
  calc 30 * δ * filtered_submodule_sequence + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ) * filtered_submodule_sequence
      = (30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ)) * filtered_submodule_sequence := by ring
    _ ≤ (30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (char_coeff_map_range p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left h_const_apply valuation_compat_3
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * supported_by_K_only * (2 * (4 * supported_by_K_only * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (char_coeff_map_range p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact log_height_bound p hp _ (le_min (aeval_homogeneous_scaling_span_integrality_transcendence p hp) (mul_nonneg hβ valuation_subring_integral.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (h_nonneg_n_kappa * (80 * supported_by_K_only ^ 2 * ε * char_coeff_map_range p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_error_bound_2
