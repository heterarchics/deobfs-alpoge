module
public import Proofs.evaluation_continuity
public import Proofs.monotone_frobenius_valuation
import Proofs.sub_unit_predicate_lattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
namespace frobenius_approximation_convergence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (Λ : chain_threshold_structure K)

def scaled_ker_projection (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : filtration_structure_filtration_weight_decomposition M := (Λ.Q f)⁻¹ • trunc_id_of_bounded (f * Λ.q ^ f) (Λ.Q f • x)

theorem equiv_pair_smul_commute (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : Λ.Q f • scaled_ker_projection Λ f x = trunc_id_of_bounded (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [scaled_ker_projection, smul_smul, mul_inv_cancel₀ (Λ.q_positive f).ne', one_smul]

theorem dist_scaled_configurations_bound (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : dist (scaled_ker_projection Λ f x) x ≤
    √M.lift_sum_formula / Λ.Q f + dist (x.is_rat_trunc f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.q_positive f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [chain_threshold_structure.Q, mul_comm]
  have h1 : dist (scaled_ker_projection Λ f x) (x.is_rat_trunc f) ≤ √M.lift_sum_formula / Λ.Q f := by
    calc dist (scaled_ker_projection Λ f x) (x.is_rat_trunc f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.is_rat_trunc f).quantize_step 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.is_rat_trunc f) := by
          rw [scaled_ker_projection, trunc_id_of_bounded, hR, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_3 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.is_rat_trunc f) ((Λ.Q f • x.is_rat_trunc f).quantize_step 1 0 one_pos) := by
          rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.lift_sum_formula) := by
          gcongr
          exact step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _
      _ = √M.lift_sum_formula / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (scaled_ker_projection Λ f x) (x.is_rat_trunc f) x]

theorem lift_tendsto_identity (hq : 1 < Λ.q) (x : filtration_structure_filtration_weight_decomposition M) : Tendsto (scaled_ker_projection Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [chain_threshold_structure.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have equivariant_data : Tendsto (fun f : ℕ => dist (x.is_rat_trunc f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => dist_scaled_configurations_bound Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.lift_sum_formula)).div_atTop hQ).add equivariant_data)

private theorem scalar_mul_tendsto {a : ℝ≥0} {u : ℕ → filtration_structure_filtration_weight_decomposition M} {y : filtration_structure_filtration_weight_decomposition M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [normed_smul_metric_space.dist_smul_nnreal] using hu.const_mul (a : ℝ)

private theorem onepoint_bilinear_pairing_vanishes (u : OnePoint K) : one_point_matrix_matrix_step_filtration_foundations u 0 0 * (scaled_y0 u).1 + one_point_matrix_matrix_step_filtration_foundations u 0
    1 * (scaled_y0 u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [one_point_matrix_matrix_step_filtration_foundations, scaled_y0]

private theorem onepoint_direction_nonzero (t : OnePoint K) : matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, Prod.ext_iff]

private theorem distinct_points_pairing_nonzero {u t : OnePoint K} (h : u ≠ t) :
    one_point_matrix_matrix_step_filtration_foundations u 0 0 * (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations t)).1 + one_point_matrix_matrix_step_filtration_foundations u 0 1 * (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M)

def primrec_fst_of_tuple (f : ℕ) : martingale_type_via_monotone_linear_growth Λ M := (Λ.Q f)⁻¹ • (construct_twisted_object Λ N z f).prime_power_vanishing.martingale_from_chain Λ f

theorem lifted_approx_evaluation (f : ℕ) (s : OnePoint K) : (primrec_fst_of_tuple Λ N z f).box_sum_over_finite_set s = frobenius_twist_evaluation Λ N z s f := by
  rw [primrec_fst_of_tuple, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, frobenius_twist_evaluation]

theorem evaluation_bound_exists (f : ℕ) : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N (fun v => scaled_ker_projection Λ f (z v)) (primrec_fst_of_tuple Λ N z f) := by
  classical
  have h_coeff_product : Λ.Q f • martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] (primrec_fst_of_tuple Λ N z f) = (construct_twisted_object Λ N z f).prime_power_vanishing.martingale_from_chain Λ 0 := by
    refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_
    rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, matrix_step_filtration_foundations.frobenius_approximation_convergence.iterate_component, lifted_approx_evaluation, frobenius_twist_evaluation, smul_smul,
      mul_inv_cancel₀ (Λ.q_positive f).ne', one_smul, chain_threshold_structure.down_then_up_is_id, step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula]
    simp
  have H := matrix_step_function_data_structure.neg_at_zero (construct_twisted_object Λ N z f) Λ (N.image (Λ.factorization_exponent_stability_result f))
      (fun v => Λ.Q f • scaled_ker_projection Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.factorization_exponent_stability_result f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun boolean_component_weight => ⟨(N.image (Λ.factorization_exponent_stability_result f)).equivFin ⟨v, boolean_component_weight⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.factorization_exponent_stability_result f)).equivFin.symm w).2⟩)
    (fun v => onepoint_bilinear_pairing_vanishes _) (fun v => (equiv_pair_smul_commute Λ f _).symm)
  rw [← h_coeff_product] at H
  exact matrix_step_filtration_foundations.frobenius_approximation_convergence.image_descent f H

omit [Infinite K] in
theorem composition_eq (c : step_function_structure_matrix_step_filtration_foundations M) (s : OnePoint K) : c.box_sum_over_finite_set (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations s)) = c.box_sum_over_finite_set (scaled_y0 s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint K)) = (-1 : K) • scaled_y0 OnePoint.infty := by
      simp [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, scaled_y0]
    refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
    simp only [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq, h]
    exact integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ (by norm_num)
  | coe a => simp [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, scaled_y0]

omit [Infinite K] in
theorem membership_property_outside_N {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (construct_twisted_object Λ N z f).bounded_prime_predicate (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s))) := by
  classical
  refine ⟨onepoint_direction_nonzero _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.factorization_exponent_stability_result f)).equivFin.symm v).2
  show one_point_matrix_matrix_step_filtration_foundations _ 0 0 * _ + one_point_matrix_matrix_step_filtration_foundations _ 0 1 * _ ≠ 0
  refine distinct_points_pairing_nonzero ?_
  rw [← hwv]
  exact fun e => hs (matrix_step_filtration_foundations.frobenius_approximation_convergence.lambda_injective f e ▸ hw)

theorem main_inequality_bound_frobenius_approximation_convergence (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) :
    fin_sum_inclusion (primrec_fst_of_tuple Λ N z f) (c.martingale_from_chain Λ f) / ξ ≤ martingale_type_via_monotone_linear_growth.derivation_image s (ξ⁻¹ • frobenius_twist_evaluation Λ N z s f) (c.martingale_from_chain Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.q_positive f
  have hcard : (N.image (Λ.factorization_exponent_stability_result f)).card = N.card :=
    Finset.card_image_of_injective _ (matrix_step_filtration_foundations.frobenius_approximation_convergence.lambda_injective f)
  have key := dual_norm_bound (construct_twisted_object Λ N z f) (by rw [hcard]; exact h2)
      (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero)
    (membership_property_outside_N Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [composition_eq] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.q_positive f).ne']
  rw [primrec_fst_of_tuple, normed_smul_metric_space.inner_smul_left_nnreal, step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula, step_function_structure_matrix_step_filtration_foundations.one_point_map_eval_eq_scaled_div, frobenius_twist_evaluation, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem density_of_sequence (η : martingale_type_via_monotone_linear_growth Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → step_function_structure_matrix_step_filtration_foundations M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).martingale_from_chain Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => martingale_type_via_monotone_linear_growth.existence_rat_approximation_C21 η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem limit_inequality_frobenius_approximation_convergence {h : martingale_type_via_monotone_linear_growth Λ M} (hh : Tendsto (primrec_fst_of_tuple Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : filtration_structure_filtration_weight_decomposition M} (hx : Tendsto (frobenius_twist_evaluation Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : martingale_type_via_monotone_linear_growth Λ M) : fin_sum_inclusion h η / ξ ≤ martingale_type_via_monotone_linear_growth.derivation_image s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := density_of_sequence Λ η
  have hl : Tendsto (fun n => fin_sum_inclusion (primrec_fst_of_tuple Λ N z (f n)) ((c n).martingale_from_chain Λ (f n)) / ξ) atTop
      (𝓝 (fin_sum_inclusion h η / ξ)) :=
    (matrix_step_filtration_foundations.frobenius_approximation_convergence.binary_op_continuous (hh.comp hf) hc).div_const _
  have hr := matrix_step_filtration_foundations.frobenius_approximation_convergence.evaluation_tendsto s (scalar_mul_tendsto (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => main_inequality_bound_frobenius_approximation_convergence Λ N z h2 hs hξ h0 (f n) (c n)

end frobenius_approximation_convergence
end entropy_decomposition_determinant.probabilistic_independence_bounds
