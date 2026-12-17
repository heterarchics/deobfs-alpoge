module
public import Proofs.test_matrix_bilinear_derivs

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion


theorem lower_bound_cubic_expression {r e M s u v m w φ ε₁ ε₂ a b c : ℝ} (hr : 0 < r) (he : 0 < e)
    (hM : 1 ≤ M) (hrM : r ≤ M) (hs : 1 ≤ s) (hu : e * s ^ 12 ≤ u) (boolean_component_weight : e * s ^ 18 ≤ v)
    (hu' : |u| ≤ M * s ^ 12) (hv' : |v| ≤ M * s ^ 18) (hφ : |φ| ≤ M * s ^ 30)
    (h₂ : |ε₂| ≤ M * s ^ 30) (h₁ : |ε₁| ≤ M * s ^ 36) (hw : |w| ≤ M * s ^ 36)
    (hmw : |m * w| ≤ M * s ^ 42) (ha : |a| ≤ M * s ^ 24) (hb : |b| ≤ M * s ^ 18)
    (hc : |c| ≤ M * s ^ 12) (h_adjoin_ratio : r * v ^ 2 = u ^ 3 - φ) (hwe : w = 2 * r * v ^ 2 + ε₂)
    (h_mw_eq : m * w = 3 * u ^ 2 * v + ε₁) (h_vanishing_graded : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6) :
    2 * r * e ^ 7 / M ^ 2 * s ^ 30 ≤
      |3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2| := by
  have omega1_relation : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have h_matroid_closure_2 : M ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have hM3 : M ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have s_pow_le : s ^ 90 ≤ s ^ 96 := pow_le_pow_right₀ hs (by norm_num)
  have hd : |ε₂ - φ| ≤ 2 * M * s ^ 30 := by
    calc |ε₂ - φ| ≤ |ε₂| + |φ| := abs_sub _ _
      _ ≤ M * s ^ 30 + M * s ^ 30 := add_le_add h₂ hφ
      _ = 2 * M * s ^ 30 := by ring
  have analytic_approx : |12 * r * u * v ^ 3 * (ε₂ - φ)| ≤ 24 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| * |v| ^ 3 * |ε₂ - φ|
        ≤ 12 * M * (M * s ^ 12) * (M * s ^ 18) ^ 3 * (2 * M * s ^ 30) := by gcongr
      _ = 24 * M ^ 6 * s ^ 96 := by ring
  have iterated_tower_bounds_2 : |3 * u * v * ε₂ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| * |v| * |ε₂| ^ 2 ≤ 3 * (M * s ^ 12) * (M * s ^ 18) * (M * s ^ 30) ^ 2 := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have implies_chain_step : |9 * u ^ 4 * v * ε₂| ≤ 9 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 9 * |u| ^ 4 * |v| * |ε₂| ≤ 9 * (M * s ^ 12) ^ 4 * (M * s ^ 18) * (M * s ^ 30) := by
          gcongr
      _ = 9 * M ^ 6 * s ^ 96 := by ring
  have cumulative_implication : |12 * r * u ^ 2 * v ^ 2 * ε₁| ≤ 12 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| ^ 2 * |v| ^ 2 * |ε₁|
        ≤ 12 * M * (M * s ^ 12) ^ 2 * (M * s ^ 18) ^ 2 * (M * s ^ 36) := by gcongr
      _ = 12 * M ^ 6 * s ^ 96 := by ring
  have field_descent_to_polynomial : |3 * u ^ 2 * ε₁ * ε₂| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| ^ 2 * |ε₁| * |ε₂| ≤ 3 * (M * s ^ 12) ^ 2 * (M * s ^ 36) * (M * s ^ 30) := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have valuation_power_ratio_2 : |3 * r * v * ε₁ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 3 * r * |v| * |ε₁| ^ 2 ≤ 3 * M * (M * s ^ 18) * (M * s ^ 36) ^ 2 := by gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have aw_sq_bound : |a * w ^ 2| ≤ M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow]
    calc |a| * |w| ^ 2 ≤ (M * s ^ 24) * (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have cast_expansion_eq : |b * (m * w) * w| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_mul b]
    calc |b| * |m * w| * |w| ≤ (M * s ^ 18) * (M * s ^ 42) * (M * s ^ 36) := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_t_sq_ge_9 : |c * (m * w) ^ 2| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_pow]
    calc |c| * |m * w| ^ 2 ≤ (M * s ^ 12) * (M * s ^ 42) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have log_bound : 3 * r * e ^ 7 * s ^ 102 ≤ 3 * r * u ^ 4 * v ^ 3 := by
    calc 3 * r * e ^ 7 * s ^ 102 = 3 * r * (e * s ^ 12) ^ 4 * (e * s ^ 18) ^ 3 := by ring
      _ ≤ 3 * r * u ^ 4 * v ^ 3 := by gcongr
  have hsum : 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 102 := by
    calc 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 6 * s ^ 96 := by gcongr
      _ = r * e ^ 7 * s ^ 102 := by ring
  set p := 3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2 with hp
  have hsplit : 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 =
      3 * r * u ^ 4 * v ^ 3 + (12 * r * u * v ^ 3 * (ε₂ - φ) + 3 * u * v * ε₂ ^ 2 +
        9 * u ^ 4 * v * ε₂ - 12 * r * u ^ 2 * v ^ 2 * ε₁ + 3 * u ^ 2 * ε₁ * ε₂ -
        3 * r * v * ε₁ ^ 2) := by
    rw [h_mw_eq, hwe]
    linear_combination (12 * r * u * v ^ 3) * h_adjoin_ratio
  have v_le_bound_expr : w ^ 2 * p = 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 +
      (a * w ^ 2 + b * (m * w) * w + c * (m * w) ^ 2) := by
    rw [hp]; ring
  have ideal_restriction_norm_bound : 2 * r * e ^ 7 * s ^ 102 ≤ w ^ 2 * p := by
    rw [v_le_bound_expr, hsplit]
    linarith [neg_abs_le (12 * r * u * v ^ 3 * (ε₂ - φ)), neg_abs_le (3 * u * v * ε₂ ^ 2),
      neg_abs_le (9 * u ^ 4 * v * ε₂), le_abs_self (12 * r * u ^ 2 * v ^ 2 * ε₁),
      neg_abs_le (3 * u ^ 2 * ε₁ * ε₂), le_abs_self (3 * r * v * ε₁ ^ 2),
      neg_abs_le (a * w ^ 2), neg_abs_le (b * (m * w) * w), neg_abs_le (c * (m * w) ^ 2)]
  have exists_lift_with_decomposition : w ^ 2 ≤ M ^ 2 * s ^ 72 := by
    calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 2 * s ^ 72 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s ^ 72)
  calc s ^ 72 * (2 * r * e ^ 7 * s ^ 30) = 2 * r * e ^ 7 * s ^ 102 := by ring
    _ ≤ w ^ 2 * p := ideal_restriction_norm_bound
    _ ≤ w ^ 2 * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (sq_nonneg w)
    _ ≤ M ^ 2 * s ^ 72 * |p| := mul_le_mul_of_nonneg_right exists_lift_with_decomposition (abs_nonneg p)
    _ = s ^ 72 * (|p| * M ^ 2) := by ring

theorem existence_of_lower_bound_for_shifted_form {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ κ s₄ : ℝ, 0 < κ ∧ 1 ≤ s₄ ∧ ∀ s u v m : ℝ, s₄ ≤ s →
      sandwich_condition e s u v → |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v| ≤ s ^ 27 →
      |partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 1 0 u v + partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u v * m| ≤
        s ^ 33 →
      κ * s ^ 30 ≤ |partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 2 0 u v +
        partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 1 1 u v * m +
        partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 2 u v * m ^ 2| := by
  obtain ⟨K₁, hK₁⟩ := cubic_form_bound_test_matrix_bilinear_expansion hγ he r
  have hK : 1 ≤ 1 + 1 / e := by have := one_div_pos.mpr he; linarith
  generalize h_k_def_2 : 1 + 1 / e = K at hK
  have hK0 : 0 ≤ K := by linarith
  have hB : 0 ≤ norm_sum_coefficients γ := by unfold norm_sum_coefficients; positivity
  obtain ⟨C, hC⟩ : ∃ C, norm_sum_coefficients γ * K ^ 7 = C := ⟨_, rfl⟩
  have valuation_compat_3 : 0 ≤ C := hC ▸ mul_nonneg hB (pow_nonneg hK0 7)
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, M = 1 + r + K + |K₁| + C + 2 * r * K ^ 2 + 3 * K ^ 3 := ⟨_, rfl⟩
  have hK2 : 0 ≤ 2 * r * K ^ 2 := by positivity
  have h_one_le_pow : 0 ≤ 3 * K ^ 3 := by positivity
  have habs : 0 ≤ |K₁| := abs_nonneg K₁
  have hM : 1 ≤ M := by linarith
  have h_height_error_eq : 0 ≤ 57 * M ^ 6 / (r * e ^ 7) := by positivity
  refine ⟨2 * r * e ^ 7 / M ^ 2, 1 + 57 * M ^ 6 / (r * e ^ 7), by positivity, by linarith, ?_⟩
  intro s u v m hs height_product_bound_height_invariance_and_dependence complex_sign_to_zmod2 hp1
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hu', hv'⟩ := sandwich_condition.bounded_by_card_product he hs1 height_product_bound_height_invariance_and_dependence
  rw [h_k_def_2] at hu' hv'
  have a1_ne_zero : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 0 u v| ≤ C * s ^ 36 := hC ▸ bilinear_coefficient_bound hγ 1 0 hK hs1 hu' hv'
  have coeff_bilinear_bound : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v| ≤ C * s ^ 30 := hC ▸ bilinear_coefficient_bound hγ 0 1 hK hs1 hu' hv'
  have h_sigma_lower_bound : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 2 0 u v| ≤ C * s ^ 24 := hC ▸ bilinear_coefficient_bound hγ 2 0 hK hs1 hu' hv'
  have bilinear_coeff_bound : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 1 u v| ≤ C * s ^ 18 := hC ▸ bilinear_coefficient_bound hγ 1 1 hK hs1 hu' hv'
  have h_coeff_bound_6 : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u v| ≤ C * s ^ 12 := hC ▸ bilinear_coefficient_bound hγ 0 2 hK hs1 hu' hv'
  simp only [coefficient_additive, test_matrix_partial_deriv_10, test_matrix_partial_deriv_01,
    bilinear_form_2_0_eval, bilinear_form_1_1_eval,
    bilinear_form_0_2_eval] at hp1 ⊢
  generalize partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 0 u v = combined_construction at a1_ne_zero hp1
  generalize partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v = cubic_residual_term at coeff_bilinear_bound hp1
  have t_pow_bound : s ^ 30 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_inter_prop : s ^ 33 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_radical_pos : s ^ 36 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
  have hφ : |u ^ 3 - r * v ^ 2| ≤ |K₁| * s ^ 30 :=
    (hK₁ s u v hs1 height_product_bound_height_invariance_and_dependence complex_sign_to_zmod2).trans (by gcongr; exact le_abs_self K₁)
  have h₂ : |-(u ^ 3 - r * v ^ 2) - cubic_residual_term| ≤ (|K₁| + C) * s ^ 30 := by
    calc |-(u ^ 3 - r * v ^ 2) - cubic_residual_term| ≤ |-(u ^ 3 - r * v ^ 2)| + |cubic_residual_term| := abs_sub _ _
      _ = |u ^ 3 - r * v ^ 2| + |cubic_residual_term| := by rw [abs_neg]
      _ ≤ |K₁| * s ^ 30 + C * s ^ 30 := add_le_add hφ coeff_bilinear_bound
      _ = (|K₁| + C) * s ^ 30 := by ring
  have h₂' : |-(u ^ 3 - r * v ^ 2) - cubic_residual_term| ≤ (|K₁| + C) * s ^ 36 :=
    h₂.trans (mul_le_mul_of_nonneg_left t_pow_bound (by linarith))
  have h₁ : |combined_construction - (3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m)| ≤
      (C + 1) * s ^ 36 := by
    calc _ ≤ |combined_construction| + |3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m| := abs_sub _ _
      _ ≤ C * s ^ 36 + s ^ 36 := add_le_add a1_ne_zero (hp1.trans h_inter_prop)
      _ = (C + 1) * s ^ 36 := by ring
  have h₁' : |combined_construction - (3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m)| ≤
      (C + 1) * s ^ 42 := h₁.trans (mul_le_mul_of_nonneg_left h_radical_pos (by linarith))
  have hw : |2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - cubic_residual_term)| ≤
      (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by
    calc _ ≤ |2 * r * v ^ 2| + |-(u ^ 3 - r * v ^ 2) - cubic_residual_term| := abs_add_le _ _
      _ = 2 * r * |v| ^ 2 + |-(u ^ 3 - r * v ^ 2) - cubic_residual_term| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_two]
      _ ≤ 2 * r * (K * s ^ 18) ^ 2 + (|K₁| + C) * s ^ 36 := by gcongr
      _ = (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by ring
  have h_mw_eq : m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - cubic_residual_term)) =
      3 * u ^ 2 * v + (combined_construction - (3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m)) := by
    ring
  have hmw : |m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - cubic_residual_term))| ≤
      (3 * K ^ 3 + C + 1) * s ^ 42 := by
    rw [h_mw_eq]
    calc _ ≤ |3 * u ^ 2 * v| +
          |combined_construction - (3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m)| := abs_add_le _ _
      _ = 3 * |u| ^ 2 * |v| +
          |combined_construction - (3 * u ^ 2 * v + combined_construction + (u ^ 3 - 3 * r * v ^ 2 + cubic_residual_term) * m)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * (K * s ^ 12) ^ 2 * (K * s ^ 18) + (C + 1) * s ^ 42 := by gcongr
      _ = (3 * K ^ 3 + C + 1) * s ^ 42 := by ring
  have h_vanishing_graded : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6 := by
    have h_dual_pair : s ≤ s ^ 6 := le_self_pow₀ hs1 (by norm_num)
    have reduction_coordinate_height_dichotomy : 57 * M ^ 6 / (r * e ^ 7) ≤ s ^ 6 := by linarith
    rw [div_le_iff₀ (by positivity)] at reduction_coordinate_height_dichotomy
    linarith
  exact lower_bound_cubic_expression hr he hM (by linarith) hs1 height_product_bound_height_invariance_and_dependence.1 height_product_bound_height_invariance_and_dependence.2.2.1
    (hu'.trans (by gcongr; linarith)) (hv'.trans (by gcongr; linarith))
    (hφ.trans (by gcongr; linarith)) (h₂.trans (by gcongr; linarith))
    (h₁.trans (by gcongr; linarith)) (hw.trans (by gcongr; linarith))
    (hmw.trans (by gcongr; linarith)) (h_sigma_lower_bound.trans (by gcongr; linarith))
    (bilinear_coeff_bound.trans (by gcongr; linarith)) (h_coeff_bound_6.trans (by gcongr; linarith)) (by ring) rfl h_mw_eq h_vanishing_graded

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
