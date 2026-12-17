module
public import Proofs.test_matrix_bilinear_derivs

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion

theorem bounds_from_linear_inequality {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem shifted_form_additivity (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v = u ^ 3 * v - r * v ^ 3 + bilinear_form_eval_test_matrix_bilinear_expansion γ u v := by
  rw [base_additive, test_matrix_eval]

theorem taylor_expansion_in_b {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) (u v b : ℝ) :
    bilinear_form_eval_test_matrix_bilinear_expansion γ u (v + b) =
      bilinear_form_eval_test_matrix_bilinear_expansion γ u v + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v * b + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u v * b ^ 2 := by
  have sum_ne_zero : partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 3 u v = 0 := coefficient_vanishes_beyond_weight hγ (by norm_num) u v
  have h := base_shifted_bilinear_decomposition γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, sum_ne_zero, coefficient_00_equals_base]

theorem lipschitz_bound_on_level_set {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → sandwich_condition e s u₀ v₀ →
      sandwich_condition e s u₁ v₁ → |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₀ v₀| ≤ s ^ 27 →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := cubic_form_bound_test_matrix_bilinear_expansion hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : weighted_degree_bound_test_matrix_bilinear_expansion (test_matrix_r r + γ) 54 := (test_matrix_weighted_degree_bound_54 r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ norm_sum_coefficients γ := by
    unfold norm_sum_coefficients
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * norm_sum_coefficients (test_matrix_r r + γ) * K ^ 7 := ⟨_, rfl⟩
  have valuation_compat_3 : 0 ≤ C := by
    have : 0 ≤ norm_sum_coefficients (test_matrix_r r + γ) := by
      unfold norm_sum_coefficients
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + norm_sum_coefficients γ * K ^ 7 + norm_sum_coefficients γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have h_ratio_bound_2 : 0 < e ^ 3 / 2 := by positivity
  have omega1_relation : 0 ≤ M := by rw [hM]; positivity
  have norm_sum_eq_m : M * (e ^ 3 / 2) =
      2 * |K₁| + norm_sum_coefficients γ * K ^ 7 + norm_sum_coefficients γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ h_mem_ideal hH₁ imaginary_part_inequality ha
  obtain ⟨hs1, h_dual_pair⟩ := bounds_from_linear_inequality omega1_relation hs
  obtain ⟨h_u0_le_u, hv₀⟩ := sandwich_condition.bounded_by_card_product he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := sandwich_condition.bounded_by_card_product he hs1 hb₁
  rw [← hK] at h_u0_le_u hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ h_mem_ideal
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨h_preimage_eq, -, h_open_preimage, -⟩ := id hb₀
  obtain ⟨-, -, h_third_component_6, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have h_v0_pos : 0 < v₀ := lt_of_lt_of_le (by positivity) h_open_preimage
  have h_pos : 0 < v₁ := lt_of_lt_of_le (by positivity) h_third_component_6
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u₁ v₀ + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have reduce_polynomial_identity_to_S : bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₁ v₁ - bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := taylor_expansion_in_b hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [shifted_form_additivity, shifted_form_additivity, h, hQ]
    ring
  have h_iterated_eval_bound : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u₁ v₀| ≤ norm_sum_coefficients γ * K ^ 7 * s ^ 30 := by
    simpa using bilinear_coefficient_bound hγ 0 1 hK1 hs1 hu₁ hv₀
  have h_eval_coeff_bound : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u₁ v₀| ≤ norm_sum_coefficients γ * K ^ 7 * s ^ 12 := by
    simpa using bilinear_coefficient_bound hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have H_product_rule : partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      norm_sum_coefficients γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul h_eval_coeff_bound hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 h_preimage_eq 3
  have h_mul_self_sqrt : 0 ≤ r * (v₁ * v₀) := by positivity
  have h_height_error_eq : (2 * |K₁| + norm_sum_coefficients γ * K ^ 7 + norm_sum_coefficients γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← norm_sum_eq_m]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have k1_s_pow_le_abs : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have prime_le_pb : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have h_exp_bound_3 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := shifted_base_approximation_error (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    h_u0_le_u hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, truncated_expansion_at_one] at hT
  have hT' : |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₁ v₀ - bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have h_exp_lower_bound : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) imaginary_part_inequality
  have h_b_ne_zero_2 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← reduce_polynomial_identity_to_S, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp h_mem_ideal
      have prime_ideal := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, prime_ideal.1, prime_ideal.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left h_exp_bound_3 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at h_b_ne_zero_2
    refine h_b_ne_zero_2.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem derivative_lower_bound {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → sandwich_condition e s u v →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := cubic_form_bound_test_matrix_bilinear_expansion hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ norm_sum_coefficients γ := by
    unfold norm_sum_coefficients
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + norm_sum_coefficients γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have hasFDeriv_re_of_hasDerivAt : 0 < r * e ^ 2 := by positivity
  have omega1_relation : 0 ≤ M := by rw [hM]; positivity
  have h_linear_bound_eq : M * (r * e ^ 2) = |K₁| + norm_sum_coefficients γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs height_product_bound_height_invariance_and_dependence complex_sign_to_zmod2 => ?_⟩
  obtain ⟨hs1, h_dual_pair⟩ := bounds_from_linear_inequality omega1_relation hs
  obtain ⟨hu, boolean_component_weight⟩ := sandwich_condition.bounded_by_card_product he hs1 height_product_bound_height_invariance_and_dependence
  rw [← hK] at hu boolean_component_weight
  have hφ := hK₁ s u v hs1 height_product_bound_height_invariance_and_dependence complex_sign_to_zmod2
  obtain ⟨-, -, cons_le_sum_pairs, -⟩ := id height_product_bound_height_invariance_and_dependence
  have htc : |partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v| ≤ norm_sum_coefficients γ * K ^ 7 * s ^ 30 := by
    simpa using bilinear_coefficient_bound hγ 0 1 hK1 hs1 hu boolean_component_weight
  have global_presentation_existence_conjecture_trivial : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 cons_le_sum_pairs 2
  have v_le_bound_expr : (|K₁| + norm_sum_coefficients γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← h_linear_bound_eq]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have k1_s_pow_le_abs : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left global_presentation_existence_conjecture_trivial hr.le
  have heq : partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v := by
    rw [coefficient_additive, test_matrix_partial_deriv_01]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v)
  linarith

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
