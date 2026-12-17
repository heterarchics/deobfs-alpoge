module
public import Proofs.step_count_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace ratio_term_properties

theorem max_expression_bounded_by_product {A b μ : ℝ} (prod_in_weight_submodule : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le prod_in_weight_submodule
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem min_truncation_lipschitz {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have prod_in_weight_submodule : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem positive_ratio_term_properties_2 (hh : 0 < h) : 0 < scaled_height h := by unfold scaled_height; positivity

theorem positive_ratio_term_properties_3 (hr : 1 ≤ r) : (0 : ℝ) < total_step_count β r := by
  have : 0 < total_step_count β r := by unfold total_step_count; omega
  exact_mod_cast this

theorem positive_ratio_term_properties_4 (hh : 0 < h) (k : ℤ) : 0 < exponential_scale h η k := mul_pos hh (Real.exp_pos _)

theorem nonneg_ratio_term_properties (hN : large_params_struct h η β r k₀) : 0 ≤ fractional_weight β r := by
  have := hN.beta_bound_4
  unfold fractional_weight
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem monotone_in_b_ratio_term_properties (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : calculate_ratio_term h β r b₁ (r * b₁) l μ ≤ calculate_ratio_term h β r b₂ (r * b₂) l μ := by
  have ha := positive_ratio_term_properties_2 hh
  have hD : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (positive_ratio_term_properties_3 hr)
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := min_truncation_lipschitz (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold calculate_ratio_term
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (scaled_height h * b₁) μ - 3 * scaled_height h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (scaled_height h * b₂) μ - 3 * scaled_height h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨analytic_approx, iterated_tower_bounds_2⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * scaled_height h * (b₂ - b₁)) * (((ceiling_step_count β r : ℝ) / 2 - l) + (ceiling_step_count β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * scaled_height h * (b₂ - b₁) - (T₂ - T₁)) * ((ceiling_step_count β r : ℝ) / 2 - ((ceiling_step_count β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ scaled_height h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem calculate_ratio_term_upper_bound (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (corollary_Q : 0 ≤ b) (hb1 : b ≤ 1) :
    calculate_ratio_term h β r b (r * b) l μ ≤ 1 := by
  have ha := positive_ratio_term_properties_2 hh
  have hD : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (positive_ratio_term_properties_3 hr)
  have hT := max_expression_bounded_by_product (μ := μ) (mul_nonneg ha.le corollary_Q)
  have valuation_subring_integral := le_max_left (0 : ℝ) (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ)
  have h_factorization_3 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold calculate_ratio_term
  rw [div_le_one hD, h_factorization_3]
  generalize max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) = T at hT valuation_subring_integral ⊢
  have e1 : T * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ T * ((ceiling_step_count β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) valuation_subring_integral
  have e2 : T * ((ceiling_step_count β r : ℝ) / 2) ≤ scaled_height h * b * ((ceiling_step_count β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : 0 ≤ scaled_height h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have bounded_rational_projection_from_linear_map : 0 ≤ scaled_height h * ceiling_step_count β r * (1 - b) := mul_nonneg (mul_nonneg ha.le r_nonneg) (by linarith)
  have bounded_height_and_index_main_implication : 0 ≤ scaled_height h * r := mul_nonneg ha.le hr0
  have nonzero_weight_existence_main_implication_chains_2 : 0 ≤ scaled_height h * ceiling_step_count β r := mul_nonneg ha.le r_nonneg
  linarith

theorem ratio_term_nonnegativity (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (μ : ℝ) {b : ℝ} (corollary_Q : 0 ≤ b) :
    0 ≤ calculate_ratio_term h β r b (r * b) l μ := by
  have ha := positive_ratio_term_properties_2 hh
  have hD : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (positive_ratio_term_properties_3 hr)
  have hT := max_expression_bounded_by_product (μ := μ) (mul_nonneg ha.le corollary_Q)
  have valuation_subring_integral := le_max_left (0 : ℝ) (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold calculate_ratio_term
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) = T at hT valuation_subring_integral ⊢
  have e1 : 0 ≤ T * ((ceiling_step_count β r : ℝ) - l) := mul_nonneg valuation_subring_integral (by linarith)
  have e2 : T * ((ceiling_step_count β r : ℝ) / 2) ≤ scaled_height h * b * ((ceiling_step_count β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : 0 ≤ scaled_height h * r * b := mul_nonneg (mul_nonneg ha.le hr0) corollary_Q
  have bounded_rational_projection_from_linear_map : 0 ≤ scaled_height h * ceiling_step_count β r * b := mul_nonneg (mul_nonneg ha.le r_nonneg) corollary_Q
  linarith

theorem ratio_term_vanishes_at_zero (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : calculate_ratio_term h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (scaled_height h * 0) μ - 3 * scaled_height h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold calculate_ratio_term
  rw [hm]
  simp

theorem eq_scaled (ω : grid_function_type) (l j : ℕ) (k : ℤ) :
    map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (calculate_ratio_term h β r (ω j k) (r * ω j k) l (exponential_scale h η k)) := by
  simp only [map_to_nnreal, NNReal.coe_mul, NNReal.coe_natCast]

theorem eq_toNNReal_opaque (ω : grid_function_type) (l j : ℕ) (k : ℤ) :
    scaled_map_function h η β r ω l j k = Real.toNNReal (calculate_ratio_term h β r (ω j k) (r * ω j k) l (exponential_scale h η k)) :=
  eq_scaled ω l j k

theorem opaque_function_monotone (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (calculate_ratio_term h β r x (r * x) l μ) ≤ Real.toNNReal (calculate_ratio_term h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (monotone_in_b_ratio_term_properties hh hr hl μ (by exact_mod_cast hxy))

theorem opaque_function_toNNReal_bound (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (calculate_ratio_term h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (calculate_ratio_term_upper_bound hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem opaque_function_at_zero_toNNReal (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (calculate_ratio_term h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (exponential_scale h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, ratio_term_vanishes_at_zero l (positive_ratio_term_properties_4 hh k), Real.toNNReal_zero]

end ratio_term_properties

end spectral_character_approximation.main_sieve_estimate

