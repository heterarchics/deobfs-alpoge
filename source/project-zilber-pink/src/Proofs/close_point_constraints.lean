module
public import Proofs.sieve_data_structure
public import Proofs.module_approximation_existence
public import Proofs.entropy_dependence_restriction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_close_point_with_constraints (w : main_construction_data_additive_combinatorics_sieve L) {T poly_bounded_at t : ℝ} (hT : 100 ≤ T) (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (main_hypothesis_bundle_instance : 1 ≤ t) (ht : t ≤ poly_bounded_at) {Θ : Type} [Fintype Θ] (Z : saturation_set → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.finite_step_range_condition y ∧ is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared poly_bounded_at T) ∧ w.conductor_sum y ≤ poly_bounded_at ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • gamma_condition w.W Z) ≤ 3 ∧
      (∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P y) (t.toNNReal • gamma_condition (w.A.res P) Z) ≤ 3) ∧
      p_adic_norm_formula y ^ 2 ≤ 10 * poly_bounded_at ^ 2 * T := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_local_analytic_frac : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_intro_var_36 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    rw [proper_analytic_action_data.H one_point_weighted_sum_probabilistic_independence_bounds]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have h_apply_11 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ T ^ 2 := by nlinarith
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
  have w_log_t : Real.log t ≤ poly_bounded_at := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have nonvanishing_log_representation : Real.log (T * t) ≤ T + poly_bounded_at := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (ceiling_w_squared_T_squared poly_bounded_at T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ poly_bounded_at * 20 * T * (1 + T + poly_bounded_at) := by
      have h_last_bound_4 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ poly_bounded_at * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ h_last_bound_4
            nlinarith
        _ ≤ poly_bounded_at * 20 * T * (1 + T + poly_bounded_at) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : poly_bounded_at * 20 * T * (1 + T + poly_bounded_at) + 3 ≤ poly_bounded_at ^ 2 * T ^ 2 := by
      have a1 : 20 * poly_bounded_at * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right homogeneous_approx_bound (by positivity : (0:ℝ) ≤ poly_bounded_at * T ^ 2)
        nlinarith [this]
      have a2 : 20 * poly_bounded_at ^ 2 * T ≤ poly_bounded_at ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ poly_bounded_at ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * poly_bounded_at * T + 3 ≤ poly_bounded_at ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ poly_bounded_at * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ poly_bounded_at * T)
        nlinarith [this]
      nlinarith
    have h3 : poly_bounded_at ^ 2 * T ^ 2 ≤ (ceiling_w_squared_T_squared poly_bounded_at T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := approximation_with_local_constraints w h_local_analytic_frac analytic_approx_3 h_apply_11 main_hypothesis_bundle_instance hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.supported_by_K_only * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right supported_by_k_3 hX
    have e2 : T * (t * T + t + 1) ≤ poly_bounded_at ^ 2 * T ^ 2 := by
      have bound_iterated : t * T ≤ poly_bounded_at * T := mul_le_mul_of_nonneg_right ht valuation_subring_integral.le
      have k_leq_R_bound : poly_bounded_at * T + poly_bounded_at + 1 ≤ poly_bounded_at ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have log_lead_exists : p_adic_norm_formula (gamma_condition w.W Z) ^ 2 = entropy_decomposition_determinant.probabilistic_independence_bounds.H Z := norm_sq_W_eq_H h_local_analytic_frac
    have finite_place_eq : p_adic_norm_formula (gamma_condition w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ p_adic_norm_formula (gamma_condition w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : p_adic_norm_formula y ≤ 3 + t * (2 * √T) := by
      have h1 : p_adic_norm_formula y ≤ dist y (t.toNNReal • gamma_condition w.W Z) + p_adic_norm_formula (t.toNNReal • gamma_condition w.W Z) :=
        dist_triangle _ _ _
      rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * p_adic_norm_formula (gamma_condition w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left finite_place_eq (by linarith)
      linarith
    have hy0 : 0 ≤ p_adic_norm_formula y := dist_nonneg
    have h_mul_le_16 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ poly_bounded_at * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + poly_bounded_at * (2 * √T)) ^ 2 ≤ 10 * poly_bounded_at ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - poly_bounded_at * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
