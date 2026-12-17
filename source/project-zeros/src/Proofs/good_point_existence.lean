module

public import Proofs.sieve_height_bound
public import Proofs.local_approx_constraints
public import Proofs.equidistribution_density
public import Proofs.entropy_dependence_restriction

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem existence_of_good_point_additive_combinatorics_sieve (w : main_construction_data_additive_combinatorics_sieve) {T homogeneous_approximation lo : ℝ} (hT : 100 ≤ T) (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (hlo : 1 ≤ lo)
    (h_lower_bound_23 : lo ≤ homogeneous_approximation) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.finite_step_range_condition x' ∧ is_step_function_matrix_step_filtration_foundations x' (ceiling_w_squared_T_squared homogeneous_approximation T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.field_map P x') (lo.toNNReal • kernel_quotient_path_construction (w.A.res P) Z) ≤ 3) ∧
      norm_from_origin x' ^ 2 ≤ 10 * homogeneous_approximation ^ 2 * T := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_apply_3 : H Z ≤ T ^ 2 := by nlinarith
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have log_inequality_2 : Real.log lo ≤ homogeneous_approximation := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have nonvanishing_log_representation : Real.log (T * lo) ≤ T + homogeneous_approximation := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ homogeneous_approximation * 20 * T * (1 + T + homogeneous_approximation) := by
      have h_last_bound_3 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ homogeneous_approximation * 20 * T * (1 + Real.log (T * lo)) := by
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
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := approximation_with_local_constraints w.f_prime_additive one_point_weighted_sum_probabilistic_independence_bounds analytic_approx h_apply_3 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have finite_place_eq : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 2 * √T := by
    have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : norm_from_origin y ≤ 3 + lo * (2 * √T) := by
    have h1 : norm_from_origin y ≤ dist y (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) + norm_from_origin (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) :=
      dist_triangle _ _ _
    rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left finite_place_eq (by linarith)
    linarith
  have hy0 : 0 ≤ norm_from_origin y := dist_nonneg
  have h_mul_le_26 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ homogeneous_approximation * (2 * √T) := mul_le_mul_of_nonneg_right h_lower_bound_23 (by positivity)
  have hsq : (3 + homogeneous_approximation * (2 * √T)) ^ 2 ≤ 10 * homogeneous_approximation ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - homogeneous_approximation * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end additive_combinatorics_sieve
