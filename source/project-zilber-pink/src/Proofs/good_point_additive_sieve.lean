module

public import Proofs.sieve_height_bound
public import Proofs.local_constraint_approximation
public import Proofs.equidistribution_density
public import Proofs.entropy_dependence_restriction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem existence_of_good_point_additive_combinatorics_sieve (w : main_construction_data_additive_combinatorics_sieve) {T poly_bounded_at lo : ℝ} (hT : 100 ≤ T) (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (hlo : 1 ≤ lo)
    (h_lower_bound_15 : lo ≤ poly_bounded_at) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.finite_step_range_condition x' ∧ is_step_function_matrix_step_filtration_foundations x' (ceiling_w_squared_T_squared poly_bounded_at T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.field_map P x') (lo.toNNReal • gamma_condition (w.A.res P) Z) ≤ 3) ∧
      p_adic_norm_formula x' ^ 2 ≤ 10 * poly_bounded_at ^ 2 * T := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_apply_11 : H Z ≤ T ^ 2 := by nlinarith
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have log_inequality : Real.log lo ≤ poly_bounded_at := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have nonvanishing_log_representation : Real.log (T * lo) ≤ T + poly_bounded_at := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (ceiling_w_squared_T_squared poly_bounded_at T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ poly_bounded_at * 20 * T * (1 + T + poly_bounded_at) := by
      have h_last_bound_4 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ poly_bounded_at * 20 * T * (1 + Real.log (T * lo)) := by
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
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := approximation_with_local_constraints w.f_prime_additive one_point_weighted_sum_probabilistic_independence_bounds analytic_approx_3 h_apply_11 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have log_lead_exists : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have finite_place_eq : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 2 * √T := by
    have h0 : 0 ≤ p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : p_adic_norm_formula y ≤ 3 + lo * (2 * √T) := by
    have h1 : p_adic_norm_formula y ≤ dist y (lo.toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) + p_adic_norm_formula (lo.toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) :=
      dist_triangle _ _ _
    rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left finite_place_eq (by linarith)
    linarith
  have hy0 : 0 ≤ p_adic_norm_formula y := dist_nonneg
  have h_mul_le_16 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ poly_bounded_at * (2 * √T) := mul_le_mul_of_nonneg_right h_lower_bound_15 (by positivity)
  have hsq : (3 + poly_bounded_at * (2 * √T)) ^ 2 ≤ 10 * poly_bounded_at ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - poly_bounded_at * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end additive_combinatorics_sieve
