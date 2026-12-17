module

public import Proofs.sieve_weight_lower_bound_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds.asymptotic_log_polynomial_decay

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 400000 in
theorem asymptotic_decay_of_log_polynomial_products (a e C d : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (x * Real.log x ^ 2 + 1) ^ 2 * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * (3 + 3 * e * Real.log x) *
          (Real.sqrt 2 * x ^ (-(a + 30) / 2)) ≤ x ^ (-8 : ℝ) / 8 ∧
      (x * Real.log x ^ 2 + 1) * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * x ^ (-120 : ℝ) ≤ x ^ (-8 : ℝ) / 8 ∧
      x ^ (-80 : ℝ) ≤ x ^ (-8 : ℝ) / 8 := by
  set K₁ : ℝ := 50 * (4 * C + 1) * d * (3 + 6 * e) with hK₁
  set K₂ : ℝ := 5 * (4 * C + 1) * d with hK₂
  refine ⟨max 8 (max (8 * K₁) (8 * K₂)), le_trans (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  have h_x_le_pow8 : 8 ≤ x := le_trans (le_max_left _ _) hx
  have eight_k_le_x : 8 * K₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_eight_k_le_x : 8 * K₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have coord_ne_zero : x ≠ 0 := hx0.ne'
  have h_nonneg_28 : 0 ≤ K₁ := by rw [hK₁]; have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 50 * (4 * C + 1)) hd) (by linarith : (0 : ℝ) ≤ 3 + 6 * e); linarith
  have h_k2_nonneg : 0 ≤ K₂ := by rw [hK₂]; exact mul_nonneg (by linarith) hd
  set s := Real.sqrt x with hs
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hx1
  have hsx : s ≤ x := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ s)
    rw [← pfaffian_as_determinant_of_submatrix, sq]; linarith
  have hs0 : 0 ≤ s := by linarith
  set option_bool_fin_pair_type := Real.log x with h_indicator_sum
  have l_pos : 0 ≤ option_bool_fin_pair_type := Real.log_nonneg hx1
  have hL : option_bool_fin_pair_type ≤ 2 * s := by
    have h1 : Real.log s = option_bool_fin_pair_type / 2 := by rw [hs, Real.log_sqrt hx0.le]
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    linarith
  have hp : ∀ n : ℕ, x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := fun n => by rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have z_sub_x_ne_zero : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, hp]
  have h120 : x ^ (-120 : ℝ) = (x ^ 120)⁻¹ := by rw [show (-120 : ℝ) = -((120 : ℕ) : ℝ) by norm_num, hp]
  have h80 : x ^ (-80 : ℝ) = (x ^ 80)⁻¹ := by rw [show (-80 : ℝ) = -((80 : ℕ) : ℝ) by norm_num, hp]
  have power_neg_bound : x ^ (-(a + 30) / 2) ≤ (x ^ 15)⁻¹ := by
    rw [← hp 15]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hrp : 0 ≤ x ^ (-(a + 30) / 2) := Real.rpow_nonneg hx0.le _
  have h_poly_coeff_nonneg : 0 ≤ x * option_bool_fin_pair_type ^ 2 + 1 := by have := mul_nonneg hx0.le (sq_nonneg option_bool_fin_pair_type); linarith
  have hA : x * option_bool_fin_pair_type ^ 2 + 1 ≤ 5 * x ^ 2 := by
    have h1 : option_bool_fin_pair_type ^ 2 ≤ 4 * x := by
      have := pow_le_pow_left₀ l_pos hL 2
      rw [mul_pow, pfaffian_as_determinant_of_submatrix] at this; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    linarith
  have hB0 : 0 ≤ x * ((4 * C + 1) * s) := mul_nonneg hx0.le (mul_nonneg (by linarith) hs0)
  have hB : Real.sqrt (2 * C * x ^ 2 * option_bool_fin_pair_type) ≤ x * ((4 * C + 1) * s) := by
    rw [show 2 * C * x ^ 2 * option_bool_fin_pair_type = x ^ 2 * (2 * C * option_bool_fin_pair_type) by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    have hz : 2 * C * option_bool_fin_pair_type ≤ ((4 * C + 1) * s) ^ 2 := by
      have h1 : 2 * C * option_bool_fin_pair_type ≤ 4 * C * s := by
        have := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 2 * C); linarith
      have hy : 1 ≤ (4 * C + 1) * s := one_le_mul_of_one_le_of_one_le (by linarith) hs1
      have h2 : (4 * C + 1) * s ≤ ((4 * C + 1) * s) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ (4 * C + 1) * s)
        rw [sq]; linarith
      have h3 : 0 ≤ C * s := mul_nonneg hC hs0
      linarith
    calc Real.sqrt (2 * C * option_bool_fin_pair_type) ≤ Real.sqrt (((4 * C + 1) * s) ^ 2) := Real.sqrt_le_sqrt hz
      _ = (4 * C + 1) * s := Real.sqrt_sq (mul_nonneg (by linarith) hs0)
  have h_e_eq_zero : 0 ≤ 3 + 3 * e * option_bool_fin_pair_type := by have := mul_nonneg he l_pos; linarith
  have hE : 3 + 3 * e * option_bool_fin_pair_type ≤ (3 + 6 * e) * s := by linarith [mul_le_mul_of_nonneg_left hL he]
  have hq : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)).trans (le_of_eq (Real.sqrt_sq (by norm_num)))
  have h_sqrt_pos : 0 ≤ Real.sqrt (2 * C * x ^ 2 * option_bool_fin_pair_type) := Real.sqrt_nonneg _
  have hx2 : 0 ≤ (5 * x ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have s1 : (x * option_bool_fin_pair_type ^ 2 + 1) ^ 2 ≤ (5 * x ^ 2) ^ 2 := pow_le_pow_left₀ h_poly_coeff_nonneg hA 2
    have s2 := mul_le_mul s1 hB h_sqrt_pos (by positivity)
    have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_right s2 hd
    have main_theorem_chain_3_main_implication_chains := mul_le_mul main_theorem_chain_2_main_implication_chains hE h_e_eq_zero (mul_nonneg (mul_nonneg (by positivity) hB0) hd)
    have hypotheses_implication_chain := mul_le_mul hq power_neg_bound hrp (by norm_num)
    have e6_weight_finset := mul_le_mul main_theorem_chain_3_main_implication_chains hypotheses_implication_chain (mul_nonneg (Real.sqrt_nonneg 2) hrp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB0) hd) (mul_nonneg (by linarith) hs0))
    have e0 : (5 * x ^ 2) ^ 2 * (x * ((4 * C + 1) * s)) * d * ((3 + 6 * e) * s) * (2 * (x ^ 15)⁻¹) =
        K₁ * x ^ 5 * s ^ 2 * (x ^ 15)⁻¹ := by rw [hK₁]; ring
    refine e6_weight_finset.trans (le_of_eq_of_le e0 ?_)
    rw [pfaffian_as_determinant_of_submatrix, z_sub_x_ne_zero]
    have e1 : K₁ * x ^ 5 * x * (x ^ 15)⁻¹ = K₁ * (x ^ 9)⁻¹ := by field_simp
    have e2 : (x ^ 8)⁻¹ / 8 = x * (x ^ 9)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have t0 : 0 ≤ (x ^ 9)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right eight_k_le_x t0
    linarith
  · have s2 := mul_le_mul hA hB h_sqrt_pos hx2
    have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_right s2 hd
    rw [h120, z_sub_x_ne_zero]
    have t0 : 0 ≤ (x ^ 120)⁻¹ := by positivity
    have main_theorem_chain_3_main_implication_chains := mul_le_mul_of_nonneg_right main_theorem_chain_2_main_implication_chains t0
    refine main_theorem_chain_3_main_implication_chains.trans ?_
    have e1 : 5 * x ^ 2 * (x * ((4 * C + 1) * s)) * d * (x ^ 120)⁻¹ = K₂ * x ^ 3 * s * (x ^ 120)⁻¹ := by
      rw [hK₂]; ring
    have e2 : (x ^ 8)⁻¹ / 8 = x ^ 112 * (x ^ 120)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have ceiling_quotient_formula : K₂ * x ^ 3 * s * (x ^ 120)⁻¹ ≤ K₂ * x ^ 3 * x * (x ^ 120)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx (mul_nonneg h_k2_nonneg (pow_nonneg hx0.le 3))) t0
    have degree_formula_local_embedding_approximation : K₂ * (x ^ 4 * (x ^ 120)⁻¹) ≤ x / 8 * (x ^ 4 * (x ^ 120)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have unit_shift_lemma : x ^ 5 ≤ x ^ 112 := pow_le_pow_right₀ hx1 (by norm_num)
    have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_right unit_shift_lemma t0
    have pair_five_eq_inv : K₂ * x ^ 3 * x * (x ^ 120)⁻¹ = K₂ * (x ^ 4 * (x ^ 120)⁻¹) := by ring
    have bounded_isotropic_set_cardinality : x / 8 * (x ^ 4 * (x ^ 120)⁻¹) = x ^ 5 * (x ^ 120)⁻¹ / 8 := by ring
    linarith
  · rw [h80, z_sub_x_ne_zero]
    have eval_rename_sum_inr_eq_aeval_map : (x ^ 8)⁻¹ / 8 = x ^ 72 * (x ^ 80)⁻¹ / 8 := by field_simp
    have k : 8 ≤ x ^ 72 := le_trans h_x_le_pow8 (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 72 by norm_num))
    have t0 : 0 ≤ (x ^ 80)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right k t0
    rw [eval_rename_sum_inr_eq_aeval_map]
    linarith

end spectral_character_approximation.energy_and_field_height_existence_thresholds.asymptotic_log_polynomial_decay

end
