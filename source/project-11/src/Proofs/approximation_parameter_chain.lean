import Proofs.monotone_family_step_improvement
import Proofs.degree_truncation_shift
import Proofs.submodule_vanishing_filter
import Proofs.evaluation_lipschitz_scaling
import Proofs.pi_submodule_lattice

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

theorem approximation_monotonicity_in_parameters : approx_monotone_prop := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP theta_in_nonunits
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem parameter_inequality_chain_main (hR : lattice_approximation.main_conjunction_of_thirty_three_properties) : iterative_bound_prop := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ h_sieve_inequality j
  have c0 : 0 ≤ S.degree_bound_formula_smooth_frame_approximation_height_bounds := S.height_basic_properties_hold.nonneg
  have nat_matrix_to_real : 0 ≤ S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 := by positivity
  have pred_trace : 0 ≤ S.beta_real_definition := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h_sqrt_two_le : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m successor_x ly hD hρ h_sum_le_height _ _ _
    simp only [pow_zero, one_mul] at hρ h_sum_le_height
    have h1 := hΦ.le y ⟨successor_x, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * norm_from_origin y.shift_by_neg_mean := mul_nonneg ha' (norm_nonneg_normed_cone_structure_2 _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m successor_x ly hD hρ h_sum_le_height hsym he hm
    have hD0 := d.depth_nonnegative successor_x
    have h_rho_bound_4 : ρ ≤ S.sum_abs_finset := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_pow_bound_4 : 2 ^ j * (2 * ρ) ≤ S.sum_abs_finset := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at h_sum_le_height
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.alpha_real_definition := mul_nonneg (Nat.cast_nonneg j) h_sieve_inequality
    have h_d_mul_d_inv : D + 2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ S.eval_with_offset := by nlinarith
    have low : S.is_meet_generated y := ⟨successor_x, ly.mono h_rho_bound_4, by linarith⟩
    obtain ⟨g, hoff, hnorm, tau_is_symm⟩ := main_result_from_hypothesis_instance hR S I y e m low hsym he (by linarith)
    have fg : A.finite_step_range_condition (g • y) := successor_x.map_scalar_mult g
    have log_cubed_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) S.sum_abs_finset := asymptotic_bounds_and_scaling.group_action_preserves_predicate (ly.mono h_rho_bound_4) g
    have Dg : d.D (g • y) = d.D y := d.degree_invariant_under_torsor g successor_x
    have main_arith_result : S.is_meet_generated (g • y) := ⟨fg, log_cubed_bound, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low main_arith_result
    have hi := hΦ.inv g y hoff low
    have binomial_gap_polynomial : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (asymptotic_bounds_and_scaling.group_action_preserves_predicate ly g)
    have height_product_bound_height_invariance_and_dependence := asymptotic_bounds_and_scaling.dimension_sum_bound d c0 S.height_basic_properties_hold.box S.sum_abs_ge_one successor_x fg (ly.mono
        h_rho_bound_4) log_cubed_bound
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) (2 *
        e + S.beta_real_definition)
      (m + S.alpha_real_definition) (successor_x.box fg) binomial_gap_polynomial (by linarith) h_pow_bound_4 (by linarith) tau_is_symm (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have h_div_le_self_2 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have height_of_finite_family_nonneg : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := norm_from_origin y.shift_by_neg_mean
    set Z := norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean
    have hY : 0 ≤ Y := norm_nonneg_normed_cone_structure_2 _
    have h_ramsey_bound : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.beta_real_definition := by linarith
    have degree_formula_local_embedding_approximation : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.beta_real_definition)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have unit_shift_lemma : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_ramsey_bound
    have pair_four_eq_neg_2 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sqrt_two_le hY) ha'
    have pair_five_eq_inv : t * (4 * e + S.beta_real_definition) ≤ a * (4 * e + S.beta_real_definition) :=
        mul_le_mul_of_nonneg_right h_div_le_self_2 hc
    have ackermann_8_realization : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.beta_real_definition) := by positivity
    nlinarith

end multivariate_polynomial_homogeneous.group_action_approximation
