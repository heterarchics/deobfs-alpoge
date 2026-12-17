module
public import Proofs.sieve_parameter_constraints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix


theorem main_inequality_chain_sieve_complexity_parameter_bounds (supported_by_K_only : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * supported_by_K_only + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (h_third_3 : Θ ^ c ≤ T) (h_scaled_bound_le_threshold : Θ ≤ T) (height_product_bound : T ≤ h)
    (t_le_l30 : T ^ 30 ≤ h) (h_cc_nonzero : 0 < η) (hη : η ≤ Θ ^ (-c)) (h_o_nonneg : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_last_bound_3 : 0 ≤ len) (hl : len ≤ N)
    (transition_matrix_existence : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20)) (h_varpi_ne_zero : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * supported_by_K_only + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (h_deriv_continuous : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ supported_by_K_only * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ supported_by_K_only * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ supported_by_K_only * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have h_cast_nonneg_4 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have theta_ne_zero : Θ ≠ 0 := h_cast_nonneg_4.ne'
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have theta_pow_four_pos : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_t_lower_bound_2 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le valuation_subring_integral height_product_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans analytic_approx height_product_bound
  have supported_by_k_3 : (0 : ℝ) ≤ supported_by_K_only := Nat.cast_nonneg _
  have omega1_relation : 0 ≤ M := by linarith
  have h_rpow_nat_cast : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hab
  have hA : (Θ ^ 4) ^ supported_by_K_only = Θ ^ (4 * (supported_by_K_only : ℝ)) := by
    rw [← pow_mul, h_rpow_nat_cast, Nat.cast_mul, Nat.cast_ofNat]
  have h_poly_coeff_nonneg : 0 ≤ (Θ ^ 4) ^ supported_by_K_only := by positivity
  have hP : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 = Θ ^ (4 * (supported_by_K_only : ℝ) + 10) := by
    rw [hA, h_rpow_nat_cast 10, ← Real.rpow_add h_cast_nonneg_4]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_cast_nonneg_4.le, h_rpow_nat_cast 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg h_cast_nonneg_4.le _
  have root_bound_from_coefficient_inequalities : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul h_cast_nonneg_4.le]
    exact Real.rpow_le_rpow hs hsy hr
  have h_sqrt_pow_bound : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact root_bound_from_coefficient_inequalities s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * supported_by_K_only + 20) →
      Θ ^ (4 * (supported_by_K_only : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (supported_by_K_only : ℝ) + 10) * s ≤ Θ ^ (4 * (supported_by_K_only : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (4 * (supported_by_K_only : ℝ) + 10 + y) := (Real.rpow_add h_cast_nonneg_4 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have two_has_norm_lt_one : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * supported_by_K_only + c₁ + 10) →
      (Θ ^ 4) ^ supported_by_K_only * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (supported_by_K_only : ℝ)) * s ≤ Θ ^ (4 * (supported_by_K_only : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (4 * (supported_by_K_only : ℝ) + y) := (Real.rpow_add h_cast_nonneg_4 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have h_sqrt_nonneg_12 := h_sqrt_pow_bound ϖ _ h_varpi_ne_zero hϖ
  have h_choice_4 := root_bound_from_coefficient_inequalities η (-c) (1 / 4) h_cc_nonzero.le hη (by norm_num)
  have hso := h_sqrt_pow_bound o _ h_o_nonneg ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg h_cast_nonneg_4.le c) h_third_3 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul h_cast_nonneg_4.le, mul_one_div] at this
    rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_neg h_cast_nonneg_4.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_cast_nonneg_4 _) h1
  have sc_t_pos : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have choice_2_aI1_n1_le_k0_2T : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_cast_nonneg_4.le _) le_rfl (by linarith)
  have choice_a_n1_bound : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) h_sqrt_nonneg_12 (by linarith only [hc, hc₁, supported_by_k_3])
  have card_le_two_pow_T : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_cc_nonzero.le _) h_choice_4 (by linarith only [hc, hc₁, supported_by_k_3])
  have choice_complex_product_le : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have p_adic_quotient_comp : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ sc_t_pos hTs (by linarith)
  have h_theta_bound_10 : (Θ ^ 4) ^ supported_by_K_only * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ sc_t_pos) p_adic_quotient_comp
    exact le_mul_of_one_le_right h_poly_coeff_nonneg (one_le_pow₀ h_defect_lower_bound)
  have le_two_pow_T : (Θ ^ 4) ^ supported_by_K_only * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * supported_by_K_only + 10) = (Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 := by ring
    have h_result_5 : (Θ ^ 4) ^ supported_by_K_only ≠ 0 := pow_ne_zero _ (pow_ne_zero _ theta_ne_zero)
    calc (Θ ^ 4) ^ supported_by_K_only * t ≤ (Θ ^ 4) ^ supported_by_K_only * (2 * h / Θ ^ (4 * supported_by_K_only + 10)) :=
          mul_le_mul_of_nonneg_left ht h_poly_coeff_nonneg
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ supported_by_K_only) ^ 3 * Θ ^ 30 = Θ ^ (12 * (supported_by_K_only : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ supported_by_K_only) ^ 3 * Θ ^ 30 = Θ ^ (12 * supported_by_K_only + 30) by ring, h_rpow_nat_cast]; norm_num
  have q_rewrite : Θ ^ (12 * (supported_by_K_only : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add h_cast_nonneg_4]
    calc Θ ^ (12 * (supported_by_K_only : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (supported_by_K_only : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (12 * (supported_by_K_only : ℝ) + 30 + -(c / 10)) := (Real.rpow_add h_cast_nonneg_4 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have poly_struct_invariance : (Θ ^ 4) ^ supported_by_K_only * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) height_bound_with_discriminant_height_and_lattice_definitions.le) hu0
    have key : ((Θ ^ 4) ^ supported_by_K_only) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ supported_by_K_only) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ supported_by_K_only) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ supported_by_K_only) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (supported_by_K_only : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ supported_by_K_only) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ supported_by_K_only) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ supported_by_K_only) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ supported_by_K_only) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (supported_by_K_only : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) h_varpi_ne_zero
        _ = 4 * h ^ 2 * (Θ ^ (12 * (supported_by_K_only : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left q_rewrite (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ supported_by_K_only * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ supported_by_K_only) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_poly_coeff_nonneg]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ supported_by_K_only * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ supported_by_K_only * B = h / 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ supported_by_K_only * t +
        (Θ ^ 4) ^ supported_by_K_only * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ supported_by_K_only * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left choice_2_aI1_n1_le_k0_2T height_bound_with_discriminant_height_and_lattice_definitions.le
    have t2 := mul_le_mul_of_nonneg_left choice_a_n1_bound height_bound_with_discriminant_height_and_lattice_definitions.le
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left card_le_two_pow_T height_bound_with_discriminant_height_and_lattice_definitions.le
    have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_left choice_complex_product_le height_bound_with_discriminant_height_and_lattice_definitions.le
    have roundtrip := mul_le_mul_of_nonneg_left p_adic_quotient_comp height_bound_with_discriminant_height_and_lattice_definitions.le
    have t8 := mul_le_mul_of_nonneg_left h_theta_bound_10 height_bound_with_discriminant_height_and_lattice_definitions.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * bound_on_bind_one_pow_lie_lattice_entry_bounds + 2 * symplectic_action_implies_matrix_en + le_two_pow_T + poly_struct_invariance + 2 * roundtrip + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt height_bound_with_discriminant_height_and_lattice_definitions.le
  have h_claim_3 : 0 < Real.sqrt h := Real.sqrt_pos.mpr height_bound_with_discriminant_height_and_lattice_definitions
  have h_ratio_eq_lam : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt height_bound_with_discriminant_height_and_lattice_definitions.le
    have := Real.log_le_sub_one_of_pos h_claim_3
    linarith
  have h_log_x_ge_one : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos height_bound_with_discriminant_height_and_lattice_definitions valuation_subring_integral) (mul_le_mul_of_nonneg_left height_product_bound height_bound_with_discriminant_height_and_lattice_definitions.le)
    rw [Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' height_bound_with_discriminant_height_and_lattice_definitions.ne'] at h1
    push_cast
    linarith
  have h_log_nonneg_59 : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx))
  have sc_threshold_lower : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg valuation_subring_integral.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact t_le_l30)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [h_deriv_continuous, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos h_cast_nonneg_4 2)) (by norm_num))]
    have mf_height_exponent_bound : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h_cast_nonneg_4.le h_scaled_bound_le_threshold 2
    have h_iterate_sum_bound : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_log_x_ge_one h_iterate_sum_bound) (by linarith only [mf_height_exponent_bound]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_t_lower_bound_2 (pow_nonneg valuation_subring_integral.le _)) h_claim_3.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right sc_threshold_lower h_claim_3.le
      _ = h := hsq
  have h_log_height_nonneg_4 : 0 ≤ X := by rw [h_deriv_continuous]; exact mul_nonneg (by positivity) h_log_nonneg_59
  have boolean_component_weight : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos h_cast_nonneg_4 2))
    have z_sub_x_ne_zero : Θ ≤ Θ ^ 8 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [theta_pow_four_pos, z_sub_x_ne_zero]) (by positivity)
      _ = Θ ^ 10 := by ring
  have h_w_nonneg_2 : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have h_shift_bound_8 : (Θ ^ 4) ^ supported_by_K_only * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left boolean_component_weight height_bound_with_discriminant_height_and_lattice_definitions.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) height_bound_with_discriminant_height_and_lattice_definitions.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg h_cast_nonneg_4.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg h_cc_nonzero.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have sqrt_nonneg_limit : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 height_bound_with_discriminant_height_and_lattice_definitions.le
    have main_theorem_chain_2_main_implication_chains : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg sqrt_nonneg_limit sc_t_pos
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) height_of_finite_family_nonneg) s2) main_theorem_chain_2_main_implication_chains
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ supported_by_K_only * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg omega1_relation h_poly_coeff_nonneg) hB0) (mul_nonneg (by positivity) h_log_nonneg_59)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg h_cast_nonneg_4.le _
  have g1 := two_has_norm_lt_one _ _ (Real.sqrt_nonneg _) h_sqrt_nonneg_12 (by linarith)
  have g2 := two_has_norm_lt_one _ _ (Real.rpow_nonneg h_cc_nonzero.le _) h_choice_4 (by linarith)
  have eta2_over_eta3_cubed := two_has_norm_lt_one _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, supported_by_k_3])
  have analytic_zeta_polynomial_dependence_result : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, supported_by_k_3]))
  have c1_nonneg : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [h_rpow_nat_cast 10, ← Real.rpow_add h_cast_nonneg_4]; congr 1; push_cast; ring
  have h_t_lower_bound_3 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [theta_pow_four_pos]) (le_self_pow₀ h_defect_lower_bound (by norm_num))) h_cast_nonneg_4.le
      _ = Θ ^ 10 := by ring
  have h_poly_eval_zero_3 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_t_lower_bound_3 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 h_defect_lower_bound
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ supported_by_K_only * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left h_shift_bound_8 omega1_relation) (mul_nonneg omega1_relation (mul_nonneg h_poly_coeff_nonneg hB0)) (mul_nonneg (by norm_num) h_cast_nonneg_4.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, theta_pow_four_pos]) hX h_log_height_nonneg_4 (mul_nonneg (by norm_num) h_cast_nonneg_4.le)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg h_cast_nonneg_4.le h_w_nonneg_2)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ supported_by_K_only * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ supported_by_K_only * B)) + (200 * N + len + 2) * X := by
      rw [h_deriv_continuous]; ring
    rw [e]
    have symplectic_action_implies_matrix_en := mul_nonneg h_cast_nonneg_4.le h_w_nonneg_2
    linarith only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en]
  · rw [c1_nonneg]
    have hI0 : 0 ≤ (Θ ^ 4) ^ supported_by_K_only * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg h_poly_coeff_nonneg (by positivity)) (by linarith only [h_o_nonneg])
    have hI : (Θ ^ 4) ^ supported_by_K_only * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ supported_by_K_only * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ supported_by_K_only * Real.sqrt ϖ + (Θ ^ 4) ^ supported_by_K_only * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ supported_by_K_only * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) analytic_zeta_polynomial_dependence_result h_o_nonneg (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, h_poly_eval_zero_3]
  · rw [c1_nonneg]; linarith only [analytic_zeta_polynomial_dependence_result, hw1, h_poly_eval_zero_3, hw0]

theorem main_inequality_abstract_sieve_complexity_parameter_bounds (supported_by_K_only : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (supported_by_K_only + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
      (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
      (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * supported_by_K_only + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (supported_by_K_only + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have c_ge_thirty : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by positivity) F.sc_T_lower_bound
  have h_o_nonneg : 0 ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral _
  have h_third_3 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.theta_power_le_threshold c le_rfl
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using F.theta_power_le_threshold 1 (by omega)
  have height_product_bound : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold error_bound_expression_gap_condition_sieve_construction linear_scale_factor
  exact main_inequality_chain_sieve_complexity_parameter_bounds supported_by_K_only (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (o₁ sc) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) (ratio_scale_factor supported_by_K_only h Θ : ℝ) hc₁ hcR F.hundred_le_Theta F.sc_T_lower_bound
    h_third_3 h_scaled_bound_le_threshold height_product_bound (F.T_pow 30 c_ge_thirty) F.h_eta_pos_4 F.eta_bound_7 h_o_nonneg F.o_one_bound F.m_lower_bound_3 (Nat.cast_nonneg _) F.lattice_norm_exp_bound
    (Nat.cast_nonneg _) F.support_exponent_le_of_norm_le_pow (Nat.cast_nonneg _) F.tail_span_le_full_span F.weight_nonneg_x F.sqrt_log_ratio_bound (NNReal.coe_nonneg _)
    F.neighborhood_ordering_transitivity _ rfl _ rfl

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
