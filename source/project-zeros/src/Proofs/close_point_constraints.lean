module
public import Proofs.weighted_sum_sieve_data
public import Proofs.galois_approximation_existence
public import Proofs.entropy_dependence_restriction

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_close_point_with_constraints (w : main_construction_data_additive_combinatorics_sieve L) {T homogeneous_approximation t : ℝ} (hT : 100 ≤ T) (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (height_eq_one_when_in_ring : 1 ≤ t) (ht : t ≤ homogeneous_approximation) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.finite_step_range_condition y ∧ is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared homogeneous_approximation T) ∧ w.rat_integral_def y ≤ homogeneous_approximation ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
      (∀ P ∈ w.multiplicative_submultiplicative, dist (w.residual_map P y) (t.toNNReal • kernel_quotient_path_construction (w.A.res P) Z) ≤ 3) ∧
      norm_from_origin y ^ 2 ≤ 10 * homogeneous_approximation ^ 2 * T := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_local_analytic_frac : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_intro_var_19 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    rw [uniform_random_variable.H one_point_weighted_sum_probabilistic_independence_bounds]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have h_apply_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ T ^ 2 := by nlinarith
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
  have w_log_t : Real.log t ≤ homogeneous_approximation := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have nonvanishing_log_representation : Real.log (T * t) ≤ T + homogeneous_approximation := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ homogeneous_approximation * 20 * T * (1 + T + homogeneous_approximation) := by
      have h_last_bound_3 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ homogeneous_approximation * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ h_last_bound_3
            nlinarith
        _ ≤ homogeneous_approximation * 20 * T * (1 + T + homogeneous_approximation) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : homogeneous_approximation * 20 * T * (1 + T + homogeneous_approximation) + 3 ≤ homogeneous_approximation ^ 2 * T ^ 2 := by
      have a1 : 20 * homogeneous_approximation * T ^ 2 ≤ homogeneous_approximation ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right homogeneous_approx_bound (by positivity : (0:ℝ) ≤ homogeneous_approximation * T ^ 2)
        nlinarith [this]
      have a2 : 20 * homogeneous_approximation ^ 2 * T ≤ homogeneous_approximation ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ homogeneous_approximation ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * homogeneous_approximation * T + 3 ≤ homogeneous_approximation ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ homogeneous_approximation * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ homogeneous_approximation * T)
        nlinarith [this]
      nlinarith
    have h3 : homogeneous_approximation ^ 2 * T ^ 2 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := approximation_with_local_constraints w h_local_analytic_frac analytic_approx h_apply_3 height_eq_one_when_in_ring hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.supported_by_K_only * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right supported_by_k_3 hX
    have e2 : T * (t * T + t + 1) ≤ homogeneous_approximation ^ 2 * T ^ 2 := by
      have choice_2_aI1_n1_le_k0_2T : t * T ≤ homogeneous_approximation * T := mul_le_mul_of_nonneg_right ht valuation_subring_integral.le
      have choice_a_n1_bound : homogeneous_approximation * T + homogeneous_approximation + 1 ≤ homogeneous_approximation ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.W Z) ^ 2 = entropy_decomposition_determinant.probabilistic_independence_bounds.H Z := norm_sq_W_eq_H h_local_analytic_frac
    have finite_place_eq : norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : norm_from_origin y ≤ 3 + t * (2 * √T) := by
      have h1 : norm_from_origin y ≤ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) + norm_from_origin (t.toNNReal • kernel_quotient_path_construction w.W Z) :=
        dist_triangle _ _ _
      rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left finite_place_eq (by linarith)
      linarith
    have hy0 : 0 ≤ norm_from_origin y := dist_nonneg
    have h_mul_le_26 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ homogeneous_approximation * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + homogeneous_approximation * (2 * √T)) ^ 2 ≤ 10 * homogeneous_approximation ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - homogeneous_approximation * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
