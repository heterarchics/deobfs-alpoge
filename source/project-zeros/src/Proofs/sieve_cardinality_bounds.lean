module
public import Proofs.scaled_approximation_bound
public import Proofs.bilinear_form_sqrt_estimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem abs_u_bounded_by_two (v : Fin 3) : ∀ u : ℤ, (some (three_point_finset v) : option_int_type) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [three_point_finset]

theorem at_least_one_bilinear_form_and_sqrt_sum_estimates {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) : 1 ≤ ceiling_step_count β r := by
  unfold ceiling_step_count
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.beta_pos_x
  linarith

theorem cardinality_bounds_for {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (integral_section_main Φ β r) ∧
      (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by
  have h1 := at_least_one_bilinear_form_and_sqrt_sum_estimates hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (integral_section_main Φ β r) = Fintype.card Φ * (r + 1) * (ceiling_step_count β r + 1) := by
    simp [integral_section_main, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : ceiling_step_count β r + 2 * r ≤ Fintype.card (integral_section_main Φ β r) := by
      rw [hc]
      have : (r + 1) * (ceiling_step_count β r + 1) ≤ Fintype.card Φ * (r + 1) * (ceiling_step_count β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem sqrt_sum_lower_bound_via_box_map {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {integral_fixed_point_structure Q : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] (hN : large_params_struct h η β r k₀) (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc)
    (hM : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))
    (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((weighted_average_construction_2.weighted_average_construction h η β r k₀ x).iterative_join h η)) {δ : ℝ}
    (box_extension_bound : corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field) δ)
    (hQ : 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (nonvanishing_log_representation : Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)
    (hX : uniform_random_variable X) :
    Real.sqrt (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) -
        zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) - δ / (total_step_count β r : ℝ) ≤
      norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) := by
  obtain ⟨hnm, hρ⟩ := cardinality_bounds_for (Φ := Φ) hN
  have analytic_approx : (1 : ℝ) ≤ sc.T := by
    have eval_sum_result : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact eval_sum_result.trans eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_quotient_prop : 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ integral_fixed_point_structure := by
    refine le_trans ?_ hQ
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [im_lower_bound_relaxation, hp]
  have hl := main_inequality_estimate_bilinear_form_and_sqrt_sum_estimates (w := w) (Φ := Φ × Fin (r + 1)) (m := ceiling_step_count β r) (Q := integral_fixed_point_structure) (Q' := Q) eval2_homogeneous_scaling_compatible_embedding_lifting
    (some (three_point_finset v)) (abs_u_bounded_by_two v) (2 * r : ℝ≥0) (hρ.trans hM) h_approx_field h_quotient_prop hQ' nonvanishing_log_representation hM X hX
  have hsum : (∑ α : integral_section_main Φ β r, ((((ceiling_step_count β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((weighted_average_construction_2.weighted_average_construction h η β r k₀ α).iterative_join h η) ((weighted_average_construction_2.weighted_average_construction h η β r k₀ α).iterative_join h η)) =
      (total_step_count β r : ℝ) ^ 2 * ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
        ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← bilinear_form_scalar_mul_bilinear_form_and_sqrt_sum_estimates, ← weighted_average_construction_2.smul_commutes_with, weighted_average_construction_2.scalar_multiple_identity hN x, weighted_average_construction_2.smul_commutes_with, bilinear_form_scalar_mul_bilinear_form_and_sqrt_sum_estimates]
    simp
  rw [hsum] at hl
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := by
    have := at_least_one_bilinear_form_and_sqrt_sum_estimates hN
    unfold total_step_count
    exact_mod_cast (by omega : 0 < ceiling_step_count β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_delta_bound_3.le] at hl
  have hE := sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0) box_extension_bound X hX
  have distance_triangle_ineq := dist_triangle ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
      (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)).Y X)
    ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
      (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X) 0
  rw [dist_comm] at hE
  have h_witness_5 : norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) =
      (total_step_count β r : ℝ)⁻¹ * norm_from_origin ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
        (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X) := by
    change norm_from_origin (((total_step_count β r : ℝ≥0))⁻¹ • _) = _
    rw [norm_smul_nnreal]
    simp
  rw [h_witness_5]
  unfold norm_from_origin at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (total_step_count β r : ℝ)⁻¹ := inv_pos.2 h_delta_bound_3
  have key : (total_step_count β r : ℝ) * Real.sqrt (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
      ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) - zmod_equidistribution_main.sieve_decay_power sc 5 - δ ≤
      dist ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
        (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ h_delta_bound_3.ne', one_mul] at this
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates
