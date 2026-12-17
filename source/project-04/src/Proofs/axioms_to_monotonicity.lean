import Proofs.orbit_symmetry_extension
import Proofs.degree_truncation_shift
import Proofs.submodule_vanishing_filter
import Proofs.evaluation_lipschitz_scaling
import Proofs.pi_submodule_lattice

open scoped NNReal BigOperators
namespace bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.Top
open bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.ultraproduct_transfer_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

theorem top_level_axioms_to_monotonicity : axioms_and_hypotheses_imply_parameter_monotonicity := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP theta_in_nonunits
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem top_level_axioms_to_iterative_bound : axioms_hypotheses_master_and_symmetry_imply_iterative_bound := by
  intro _ _ _ h_weighted_bound_4 A d n S I Φ a a' μ hΦ ha ha' hμ h_sieve_inequality j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have nat_matrix_to_real : 0 ≤ S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have pred_trace : 0 ≤ S.trace_and_rank_formula := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have h_sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m successor_x ly hD hρ h_sum_le_height _ _ _
    have hD0 := d.depth_nonnegative successor_x
    simp only [pow_zero, one_mul] at hρ h_sum_le_height
    have low : S.main_arithmetic_geometry_results y := ⟨successor_x, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean
    have h2 : 0 ≤ a' * norm_from_origin y.shift_by_neg_mean := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m successor_x ly hD hρ h_sum_le_height hsym he hm
    have hD0 := d.depth_nonnegative successor_x
    have h_rho_bound_5 : ρ ≤ S.cubic_rational_function_identity := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_pow_bound_3 : 2 ^ j * (2 * ρ) ≤ S.cubic_rational_function_identity := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h_sum_le_height
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.sieve_constant := mul_nonneg (Nat.cast_nonneg j) h_sieve_inequality
    have h_d_mul_d_inv : D + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2 ≤ S.hensel_lift_main := by nlinarith
    have low : S.main_arithmetic_geometry_results y := ⟨successor_x, ly.mono h_rho_bound_5, by linarith⟩
    have lemma_nat_inequality : m + 2 * S.sieve_constant < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, tau_is_symm⟩ := h_weighted_bound_4 S I y e m low hsym he lemma_nat_inequality
    have fg : A.finite_step_range_condition (g • y) := successor_x.to_mv_poly_unit g
    have log_cubed_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) S.cubic_rational_function_identity := asymptotic_bounds_and_scaling.group_action_preserves_predicate (ly.mono h_rho_bound_5) g
    have log_cubed_bound_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) ρ := asymptotic_bounds_and_scaling.group_action_preserves_predicate ly g
    have Dg : d.D (g • y) = d.D y := d.degree_invariant_under_torsor g successor_x
    have main_arith_result : S.main_arithmetic_geometry_results (g • y) := ⟨fg, log_cubed_bound, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low main_arith_result
    have hi := hΦ.inv g y hoff low
    have tsum_of_false_is_zero : A.finite_step_range_condition (y ⊞₂ g • y) := successor_x.box fg
    have log_deriv_power_rule_log_derivative_valuation_ring : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box log_cubed_bound_2
    have height_product_bound_height_invariance_and_dependence := asymptotic_bounds_and_scaling.dimension_sum_bound d c0 S.hA.box S.one_le successor_x fg (ly.mono h_rho_bound_5) log_cubed_bound
    have h_structure : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2 := by linarith
    have h_scaled_bound_12 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) ≤ S.hensel_lift_main := by linarith
    have coroot_commutes_with_other_e : 0 ≤ 2 * e + S.trace_and_rank_formula := by linarith
    have param_constraints : m + S.sieve_constant + 2 * (j : ℝ) * S.sieve_constant < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) (2 * e + S.trace_and_rank_formula) (m + S.sieve_constant)
      tsum_of_false_is_zero log_deriv_power_rule_log_derivative_valuation_ring h_structure h_pow_bound_3 h_scaled_bound_12 tau_is_symm coroot_commutes_with_other_e param_constraints
    have integral_valued_implies_bounded_denominator : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have zero_character_bounded_denominator : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have h_div_le_self_2 : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha integral_valued_implies_bounded_denominator
    have height_of_finite_family_nonneg : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with ht_def
    set s := Real.sqrt 2 with hs
    set Y := norm_from_origin y.shift_by_neg_mean with h_y_def_4
    set Z := norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean with z_def_3
    have hY : 0 ≤ Y := norm_nonneg_normed_cone_structure_2 _
    have h_ramsey_bound : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.trace_and_rank_formula := by linarith
    have degree_formula_local_embedding_approximation : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.trace_and_rank_formula)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have unit_shift_lemma : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_ramsey_bound
    have pair_four_eq_neg : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sqrt_two_le hY) ha'
    have pair_five_eq_inv : t * (4 * e + S.trace_and_rank_formula) ≤ a * (4 * e + S.trace_and_rank_formula) := mul_le_mul_of_nonneg_right h_div_le_self_2 hc
    have bounded_isotropic_set_cardinality : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.trace_and_rank_formula) := mul_nonneg (by linarith) (by linarith)
    have ackermann_7_realization : 0 ≤ a' * Y := mul_nonneg ha' hY
    have ackermann_8_realization : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.trace_and_rank_formula) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.Top
