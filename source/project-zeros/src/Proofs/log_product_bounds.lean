module

public import Proofs.sieve_weight_lower_bound_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds.nested_product_and_log_cubic_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_inverse_power_bound {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (h_shifted_arg_fin : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at h_shifted_arg_fin
      simp at h_shifted_arg_fin
      linarith
    · exact_mod_cast h
  have h_last_component_37 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [h_shifted_arg_fin]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have v_le_bound_expr : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left h_last_component_37 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have h_nonneg_n1_eta : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) h_last_component_37
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt v_le_bound_expr)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem log_lower_bound_from_beta (E : main_structure_spectral_character_approximation L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.exponential_threshold_diophantine_approximation_main_10 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.h_n1_lower_bound; positivity) E.g.h_eta_pos_4
  rw [le_div_iff₀ hN]
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem log_cubic_upper_bound_nested_product_and_log_cubic_bounds {x e q₀ : ℝ} (hx : 1 ≤ x) (integral_valued_implies_bounded_denominator : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem product_bound_via_parameters {iN cN Sf Pm d J sF L₀ Λ F X s character_span_and_polynomial_separation carlson_lucks_ideal prime_scaled_bound product_manifold_block_decomposition B : ℝ} (epsilon_bound_v2 : 0 ≤ iN) (pow_le_house_pow : 0 < cN)
    (h_finite_4 : Sf ≤ d * J * sF) (left_kernel_of_one_minus_eps : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ product_manifold_block_decomposition) (hd : 0 ≤ d) (l0_ne_zero : 0 ≤ L₀)
    (l_nonneg : L₀ ≤ Λ) (h_max_ideal_fg : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (p_eq_maximal_ideal : Pm = F * s * character_span_and_polynomial_separation) (hs0 : 0 ≤ s)
    (hs : s ≤ prime_scaled_bound) (isderm_nonneg : 0 ≤ character_span_and_polynomial_separation) (h_bound_31 : character_span_and_polynomial_separation ≤ carlson_lucks_ideal) (hfin : X ^ 2 * carlson_lucks_ideal * d * Λ * product_manifold_block_decomposition ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ prime_scaled_bound * B := by
  have hF0 : 0 ≤ F := h_max_ideal_fg.trans hsF
  have h_log_height_nonneg_4 : 0 ≤ X := hF0.trans hF
  have h_frac_simplify : 0 ≤ prime_scaled_bound := hs0.trans hs
  have h_nonneg_carlson_lucks : 0 ≤ carlson_lucks_ideal := isderm_nonneg.trans h_bound_31
  have h_log_height_nonneg_2 : 0 ≤ product_manifold_block_decomposition := le_trans (mul_nonneg epsilon_bound_v2 (inv_nonneg.2 pow_le_house_pow.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [p_eq_maximal_ideal]; exact mul_nonneg (mul_nonneg hF0 hs0) isderm_nonneg
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_finite_4 (mul_nonneg pow_le_house_pow.le hP0)) epsilon_bound_v2
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [left_kernel_of_one_minus_eps]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * prime_scaled_bound * carlson_lucks_ideal := by
    rw [p_eq_maximal_ideal]
    have h4 : F * s * character_span_and_polynomial_separation ≤ F * prime_scaled_bound * carlson_lucks_ideal :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) h_bound_31 isderm_nonneg (mul_nonneg hF0 h_frac_simplify)
    have h5 : sF * (F * s * character_span_and_polynomial_separation) ≤ F * (F * prime_scaled_bound * carlson_lucks_ideal) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) isderm_nonneg) hF0
    have reduction_coordinate_height_dichotomy : F * (F * prime_scaled_bound * carlson_lucks_ideal) ≤ X * (X * prime_scaled_bound * carlson_lucks_ideal) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF h_frac_simplify) h_nonneg_carlson_lucks)
        (mul_nonneg (mul_nonneg hF0 h_frac_simplify) h_nonneg_carlson_lucks) h_log_height_nonneg_4
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ product_manifold_block_decomposition * (d * Λ * (X ^ 2 * prime_scaled_bound * carlson_lucks_ideal)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left l_nonneg hd) h3 (mul_nonneg h_max_ideal_fg hP0)
      (mul_nonneg hd (l0_ne_zero.trans l_nonneg))) (mul_nonneg (mul_nonneg hd l0_ne_zero) (mul_nonneg h_max_ideal_fg hP0)) h_log_height_nonneg_2
  have z_sub_x_ne_zero : product_manifold_block_decomposition * (d * Λ * (X ^ 2 * prime_scaled_bound * carlson_lucks_ideal)) = prime_scaled_bound * (X ^ 2 * carlson_lucks_ideal * d * Λ * product_manifold_block_decomposition) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ prime_scaled_bound * (X ^ 2 * carlson_lucks_ideal * d * Λ * product_manifold_block_decomposition) := h7.trans z_sub_x_ne_zero.le
    _ ≤ prime_scaled_bound * B := mul_le_mul_of_nonneg_left hfin h_frac_simplify

theorem nested_product_bound {iN nat_seq_to_real_seq d alg_closure_zmod_p_unitary_approximation_setup T Z y Pm F X s character_span_and_polynomial_separation carlson_lucks_ideal prime_scaled_bound B : ℝ} (h_inv_sqrt_nonneg : 0 ≤ iN) (epsilon_bound_v2 : iN ≤ 1) (aux_hypothesis : 0 ≤ nat_seq_to_real_seq)
    (h_is_integral_16 : nat_seq_to_real_seq ≤ Z) (hd : 0 ≤ d) (h_nonneg_55 : 0 ≤ alg_closure_zmod_p_unitary_approximation_setup) (h_eta_2 : alg_closure_zmod_p_unitary_approximation_setup ≤ Z) (jac_det_field : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (p_eq_maximal_ideal : Pm = F * s * character_span_and_polynomial_separation) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ prime_scaled_bound) (isderm_nonneg : 0 ≤ character_span_and_polynomial_separation)
    (h_bound_31 : character_span_and_polynomial_separation ≤ carlson_lucks_ideal) (hfin : X * carlson_lucks_ideal * d * y ≤ B) :
    iN * (nat_seq_to_real_seq * (d * (alg_closure_zmod_p_unitary_approximation_setup * (T⁻¹ * Pm)))) ≤ prime_scaled_bound * B := by
  have h_z_nonneg : 0 < Z := by linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_frac_simplify : 0 ≤ prime_scaled_bound := hs0.trans hs
  have h_nonneg_carlson_lucks : 0 ≤ carlson_lucks_ideal := isderm_nonneg.trans h_bound_31
  have hP0 : 0 ≤ Pm := by rw [p_eq_maximal_ideal]; exact mul_nonneg (mul_nonneg hF0 hs0) isderm_nonneg
  have p_eq_maximal_ideal : Pm ≤ X * prime_scaled_bound * carlson_lucks_ideal := by
    rw [p_eq_maximal_ideal]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) h_bound_31 isderm_nonneg (mul_nonneg (hF0.trans hF) h_frac_simplify)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ valuation_subring_integral, inv_mul_eq_div, le_div_iff₀ h_z_nonneg]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 h_z_nonneg.le) hy
  have log_lower_bound : 0 ≤ T⁻¹ := inv_nonneg.2 valuation_subring_integral.le
  have h1 : iN * (nat_seq_to_real_seq * (d * (alg_closure_zmod_p_unitary_approximation_setup * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul epsilon_bound_v2 (mul_le_mul h_is_integral_16 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_eta_2
      (mul_nonneg log_lower_bound hP0)) hd) (mul_nonneg hd (mul_nonneg h_nonneg_55 (mul_nonneg log_lower_bound hP0))) h_z_nonneg.le)
      (mul_nonneg aux_hypothesis (mul_nonneg hd (mul_nonneg h_nonneg_55 (mul_nonneg log_lower_bound hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * prime_scaled_bound * carlson_lucks_ideal)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left p_eq_maximal_ideal hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * prime_scaled_bound * carlson_lucks_ideal)) = prime_scaled_bound * (X * carlson_lucks_ideal * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ prime_scaled_bound * B := mul_le_mul_of_nonneg_left hfin h_frac_simplify

end spectral_character_approximation.energy_and_field_height_existence_thresholds.nested_product_and_log_cubic_bounds

end
