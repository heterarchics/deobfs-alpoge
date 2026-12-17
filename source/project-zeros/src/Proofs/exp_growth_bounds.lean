module

public import Proofs.prime_sum_integral

@[expose] public section

namespace spectral_character_approximation

theorem exp_lower_bound_linear {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem existence_of_constant_for_ennreal_bound {κ : ℝ} (hκ : 0 < κ) (A eval_to_pair_zmod : ℝ) (hA : 0 ≤ A) : ∃ product_triple_homomorphism : ℝ, 0 < product_triple_homomorphism ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (eval_to_pair_zmod * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (product_triple_homomorphism / 4 * B ^ 2) + 2 * ENNReal.ofReal (product_triple_homomorphism / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max eval_to_pair_zmod 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have h_sqrt_pos_2 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have pfaffian_as_determinant_of_submatrix : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ' => ?_⟩
  have etale_lifting_3 : 0 ≤ B ^ 2 := sq_nonneg B
  have hz_property : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact one_point_weighted_sum_probabilistic_independence_bounds.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) etale_lifting_3))
  have z_squared_bound : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have h_weighted_sum_ne_zero : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul hz_property z_squared_bound h_weighted_sum_ne_zero (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA h_sqrt_pos_2.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK h_sqrt_pos_2.le
    have reduction_coordinate_height_dichotomy : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 etale_lifting_3

theorem existence_of_small_parameters_for_growth_bound {κ : ℝ} (hκ : 0 < κ) (eval_to_pair_zmod A C1 carlson_lucks_ideal : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ T_ge_ten_pow_eight : ℝ, 1 ≤ T_ge_ten_pow_eight ∧ ∀ T : ℝ, T_ge_ten_pow_eight ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * eval_to_pair_zmod * (logarithmic_main_term (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + carlson_lucks_ideal * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * logarithmic_main_term (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have transition_matrix_existence : 0 < k := by positivity
  set h_zero_smul := (|A| * |C1| + 3) / k + 3 with l_pos
  have three_le_bound : 3 ≤ h_zero_smul := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have algebra_map_mem_2 : |A| * |C1| * h_zero_smul + 3 ≤ k * h_zero_smul ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * h_zero_smul := by
      rw [l_pos, mul_add, mul_div_cancel₀ _ transition_matrix_existence.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h_zero_smul)
    nlinarith
  have h_exp_bound_19 : 5 < Real.exp h_zero_smul := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ h_zero_smul by linarith)
    nlinarith
  have kernel_nonzero_2 : Real.exp h_zero_smul - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp h_zero_smul - 1)) with hε
  have h_eps_pos : 0 < ε := by
    have : 0 < Real.exp h_zero_smul - 1 := by linarith
    positivity
  have h_eps_lt : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp h_zero_smul := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = h_zero_smul := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp h_zero_smul) with hδ
  have h_delta_2 : 0 < δ := by positivity
  set M := |c * eval_to_pair_zmod| * (h_zero_smul + 1) + |A| * (1 + |C1|) + |carlson_lucks_ideal| with hM
  have omega1_relation : 0 ≤ M := by positivity
  refine ⟨ε, h_eps_pos, h_eps_lt, δ, h_delta_2, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have h_t_pos_2 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with h_u0_def
  have h_mem_filter : T / u0 = 1 / (2 * ε) := by
    rw [h_u0_def]
    field_simp
  have hB : logarithmic_main_term u0 T = u0 * h_zero_smul := by
    unfold logarithmic_main_term
    rw [h_mem_filter, hL]
  rw [hB, hL, he1]
  have h_first_component_3 : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp h_zero_smul = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have h_exp_eq : A * (u0 ^ 2 * (δ * Real.exp h_zero_smul)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * eval_to_pair_zmod * (u0 * h_zero_smul + u0) ≤ |c * eval_to_pair_zmod| * ((h_zero_smul + 1) * u0) := by
    rw [show c * eval_to_pair_zmod * (u0 * h_zero_smul + u0) = c * eval_to_pair_zmod * ((h_zero_smul + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * h_zero_smul)) ≤ |A| * (u0 ^ 2 * (|C1| * h_zero_smul)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have coeff_map_2 : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have homogeneous_ideal_mem : carlson_lucks_ideal * u0 ≤ |carlson_lucks_ideal| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have transfer_prop_a : (|A| * |C1| * h_zero_smul + 3) * u0 ^ 2 ≤ k * (u0 * h_zero_smul) ^ 2 := by
    have := mul_le_mul_of_nonneg_right algebra_map_mem_2 (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have reduction_coordinate_height_dichotomy : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le h_first_component_3 h_first_component_3
    linarith
  linarith

end spectral_character_approximation
