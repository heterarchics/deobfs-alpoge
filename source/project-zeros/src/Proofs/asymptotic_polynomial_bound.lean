module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.prime_weight_entropy_bounds

theorem energy_difference_inequality (d carlson_lucks_ideal hilbert_irreducibility_condition def_index_map : ℝ) (hd : 1 ≤ d) (quotient_group_bound : 1 ≤ carlson_lucks_ideal) (h_param_14 : 1 ≤ hilbert_irreducibility_condition) (h_main_goal : 0 ≤ def_index_map) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq zmod_q_independence m log_card_bound : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + carlson_lucks_ideal * Real.log x →
      0 ≤ zmod_q_independence → zmod_q_independence ≤ hilbert_irreducibility_condition * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ log_card_bound → log_card_bound ≤ def_index_map →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * zmod_q_independence + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          log_card_bound * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have moller_character_formula : 0 ≤ d := by linarith
  have h_nonneg_carlson_lucks : 0 ≤ carlson_lucks_ideal := by linarith
  have h_irred_nonneg : 0 ≤ hilbert_irreducibility_condition := by linarith
  set C : ℝ := 210 * carlson_lucks_ideal ^ 2 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) + 44 * d * carlson_lucks_ideal * def_index_map with h_c_def_3
  have valuation_compat_3 : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq zmod_q_independence m log_card_bound h_log_pos_6 hlq h_log_nonneg_39 h_l_ne_zero_2 hm0 hm h_membership_2 h_l_bound
  have h_lower_bound_43 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have h_y_in_ball : 4 ≤ y := by nlinarith
  have h_c_exists : C ≤ y := by nlinarith
  have nonvanishing_log_representation : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have h_log_nonneg_59 : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_locally_noetherian : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_carlson_lucks_lower : 1 ≤ carlson_lucks_ideal * y := by nlinarith
  have hq : lq ≤ 3 * carlson_lucks_ideal * y := by nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : zmod_q_independence ≤ 2 * hilbert_irreducibility_condition * y := by nlinarith
  have monomial_degree_lt : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * zmod_q_independence + 1) ≤ 11 * d * hilbert_irreducibility_condition * y ^ 3 := by
    have hA : d * m * zmod_q_independence ≤ d * (5 * y ^ 4) * (2 * hilbert_irreducibility_condition * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left monomial_degree_lt moller_character_formula) one_point_weighted_sum_probabilistic_independence_bounds h_log_nonneg_39 (by positivity)
    have h_one_le_prod_4 : 1 ≤ d * hilbert_irreducibility_condition := one_le_mul_of_one_le_of_one_le hd h_param_14
    have bounded_dependence_2 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * hilbert_irreducibility_condition * y ^ 5 := one_le_mul_of_one_le_of_one_le h_one_le_prod_4 bounded_dependence_2
    have hQ : 1 ≤ 11 * d * hilbert_irreducibility_condition * y := by
      have := one_le_mul_of_one_le_of_one_le h_one_le_prod_4 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * hilbert_irreducibility_condition * y ^ 5) ≤ 11 * (d * hilbert_irreducibility_condition * y ^ 5) * (11 * d * hilbert_irreducibility_condition * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * zmod_q_independence + 1 ≤ (11 * d * hilbert_irreducibility_condition * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * zmod_q_independence + 1) ≤ Real.sqrt ((11 * d * hilbert_irreducibility_condition * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * hilbert_irreducibility_condition * y ^ 3 := Real.sqrt_sq (by positivity)
  have pfaffian_as_determinant_of_submatrix : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * carlson_lucks_ideal * y ^ 3 := by
    have h_sq_eq_product : 1 ≤ y ^ 2 := by linarith
    have h_eval_pair : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ carlson_lucks_ideal * y ^ 2 := mul_le_mul_of_nonneg_right quotient_group_bound (by positivity)
    have e2 : carlson_lucks_ideal * y ≤ carlson_lucks_ideal * (y * y) := mul_le_mul_of_nonneg_left (by linarith) h_nonneg_carlson_lucks
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * carlson_lucks_ideal * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * carlson_lucks_ideal * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have carlson_lucks_bound : 1 ≤ 22 * d * carlson_lucks_ideal := by
      have := one_le_mul_of_one_le_of_one_le hd quotient_group_bound
      linarith
    have h3 : 22 * d * carlson_lucks_ideal * y ^ 2 ≤ 22 * d * carlson_lucks_ideal * y ^ 2 * (22 * d * carlson_lucks_ideal) :=
      le_mul_of_one_le_right (by positivity) carlson_lucks_bound
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * carlson_lucks_ideal * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * carlson_lucks_ideal * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * carlson_lucks_ideal * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * carlson_lucks_ideal * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * carlson_lucks_ideal * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * carlson_lucks_ideal * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * zmod_q_independence + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * carlson_lucks_ideal * y) * (1 + 2 * (3 * carlson_lucks_ideal * y)) := by
    have h := mul_le_mul hq hq h_log_pos_6 (by positivity)
    linarith
  have hT := add_le_add hs1 pfaffian_as_determinant_of_submatrix
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * carlson_lucks_ideal * y) * (1 + 2 * (3 * carlson_lucks_ideal * y))) :=
    mul_le_mul monomial_degree_lt hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : log_card_bound * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      def_index_map * (2 * (y ^ 2) ^ 2) * (22 * d * carlson_lucks_ideal * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_l_bound (by positivity)) pfaffian_as_determinant_of_submatrix (by positivity) (by positivity)
  have hK : 0 ≤ 30 * carlson_lucks_ideal * y ^ 8 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) := by positivity
  have h7 : 1 + 6 * carlson_lucks_ideal * y ≤ 7 * carlson_lucks_ideal * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * carlson_lucks_ideal * y) * (1 + 2 * (3 * carlson_lucks_ideal * y))) *
      (11 * d * hilbert_irreducibility_condition * y ^ 3 + 22 * d * carlson_lucks_ideal * y ^ 3) ≤
      210 * carlson_lucks_ideal ^ 2 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) * y ^ 9 :=
    calc _ = 30 * carlson_lucks_ideal * y ^ 8 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) * (1 + 6 * carlson_lucks_ideal * y) := by ring
      _ ≤ 30 * carlson_lucks_ideal * y ^ 8 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) * (7 * carlson_lucks_ideal * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : def_index_map * (2 * (y ^ 2) ^ 2) * (22 * d * carlson_lucks_ideal * y ^ 3) ≤ 44 * d * carlson_lucks_ideal * def_index_map * y ^ 9 :=
    calc _ = 44 * d * carlson_lucks_ideal * def_index_map * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * carlson_lucks_ideal * def_index_map * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have reduction_coordinate_height_dichotomy : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right h_c_exists (by positivity)
  have z_sub_x_ne_zero : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have h_sub_ne_zero : 210 * carlson_lucks_ideal ^ 2 * (11 * d * hilbert_irreducibility_condition + 22 * d * carlson_lucks_ideal) * y ^ 9 + 44 * d * carlson_lucks_ideal * def_index_map * y ^ 9 = C * y ^ 9 := by
    rw [h_c_def_3]; ring
  linarith

end spectral_character_approximation.prime_weight_entropy_bounds

end
