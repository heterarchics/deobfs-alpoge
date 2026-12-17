module

public import Proofs.sieve_weighted_bounds
public import Proofs.sieve_constant_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_inequality_x6 {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have reduction_coordinate_height_dichotomy : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem log_square_lower_bound (β₀ A a : ℝ) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo + Real.log Q + tendsto_to_zero_transverse_tendsto.sc.n * R.rescaled_eta * (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx
  have hx2 : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := (le_max_left _ _).trans hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have l_ne_one : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
  have hs := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have hh : 1 ≤ tendsto_to_zero_transverse_tendsto.h := by
    have : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.t_pow_le_h]
  have h_lo_le_one : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by
    have : (1 : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.lower_endpoint_bound]
  have hlo : Real.log tendsto_to_zero_transverse_tendsto.sc.lo ≤ |B| * Real.log tendsto_to_zero_transverse_tendsto.x :=
    calc Real.log tendsto_to_zero_transverse_tendsto.sc.lo ≤ Real.log tendsto_to_zero_transverse_tendsto.sc.Y := Real.log_le_log (by linarith) tendsto_to_zero_transverse_tendsto.sc.lo_bounded_by_Y
      _ ≤ B * Real.log tendsto_to_zero_transverse_tendsto.x := hs.log_y_bound_4
      _ ≤ |B| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.q_le_k0)
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have h_setoid_ker_pos : 0 ≤ R.rescaled_eta := div_nonneg hη.le (Nat.cast_nonneg _)
  have h_move_eq_2 : R.rescaled_eta ≤ tendsto_to_zero_transverse_tendsto.η * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹ := by
    have h := R.eta_bound_2
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have k_eta_bound_2 : (tendsto_to_zero_transverse_tendsto.K : ℝ) * tendsto_to_zero_transverse_tendsto.η = Real.log tendsto_to_zero_transverse_tendsto.x := tendsto_to_zero_transverse_tendsto.frame_K_transformation
  have h_bound_117 : tendsto_to_zero_transverse_tendsto.η ≤ 1 / 50 := tendsto_to_zero_transverse_tendsto.eta_bound_7
  have pow_le_pow_5 : 0 < tendsto_to_zero_transverse_tendsto.x ^ 6 := by positivity
  have nonvanishing_log_representation : Real.log tendsto_to_zero_transverse_tendsto.x + 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * R.rescaled_eta * (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have power_bound_9 : 0 ≤ (tendsto_to_zero_transverse_tendsto.K : ℝ) + 2 + 4 := by positivity
    have bounded_integer_matrix_span : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * R.rescaled_eta ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * (tendsto_to_zero_transverse_tendsto.η * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹) :=
      mul_le_mul hn h_move_eq_2 h_setoid_ker_pos (by linarith)
    calc (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * R.rescaled_eta * ((tendsto_to_zero_transverse_tendsto.K : ℝ) + 2 + 4)
        ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * (tendsto_to_zero_transverse_tendsto.η * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹) * ((tendsto_to_zero_transverse_tendsto.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right bounded_integer_matrix_span power_bound_9
      _ = (tendsto_to_zero_transverse_tendsto.x + 1) * ((tendsto_to_zero_transverse_tendsto.K : ℝ) * tendsto_to_zero_transverse_tendsto.η + 6 * tendsto_to_zero_transverse_tendsto.η) * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹ := by ring
      _ ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * tendsto_to_zero_transverse_tendsto.x * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 pow_le_pow_5.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [k_eta_bound_2]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one pow_le_pow_5).2 (polynomial_inequality_x6 hx2)
  have h4 : 3 * |B| * Real.log tendsto_to_zero_transverse_tendsto.x + Real.log K₀ + 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log tendsto_to_zero_transverse_tendsto.x),
      mul_nonneg (sub_nonneg.2 l_ne_one) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end spectral_character_approximation.stepped_function_inequalities
