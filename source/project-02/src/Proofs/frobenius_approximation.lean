module

public import Proofs.evaluation_continuity
public import Proofs.weight_shift_construction
import Proofs.orthogonal_pair_congruence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
namespace frobenius_approximation_convergence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (Λ : chain_threshold_structure K)

def approximation_step_frobenius_approximation_convergence (f : ℕ) (x : weight_support_and_adic_conditions M) : weight_support_and_adic_conditions M := (Λ.Q f)⁻¹ • step_function_truncate (f * Λ.q ^ f) (Λ.Q f • x)

theorem approximation_step_scaled_identity (f : ℕ) (x : weight_support_and_adic_conditions M) : Λ.Q f • approximation_step_frobenius_approximation_convergence Λ f x = step_function_truncate (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [approximation_step_frobenius_approximation_convergence, ← mul_smul, mul_inv_cancel₀ (Λ.q_positive f).ne', one_smul]

theorem dist_scaled_configurations_bound (f : ℕ) (x : weight_support_and_adic_conditions M) : dist (approximation_step_frobenius_approximation_convergence Λ f x) x ≤ √M.top_val / Λ.Q f + dist (x.is_unit_dilation f) x := by
  have Q := (Λ.q_positive f).ne'
  have clip : (Λ.Q f • x).is_unit_dilation (f * Λ.q ^ f : ℕ) = Λ.Q f • x.is_unit_dilation f := by
    rw [← step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 Q, chain_threshold_structure.Q, Nat.cast_mul, mul_comm]
  have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos (Λ.Q f • x.is_unit_dilation f)
  refine (dist_triangle _ (x.is_unit_dilation f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.q_positive f)), ← normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, approximation_step_scaled_identity, step_function_truncate, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_z_v (hq : 1 < Λ.q) (x : weight_support_and_adic_conditions M) : Tendsto (approximation_step_frobenius_approximation_convergence Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [chain_threshold_structure.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((step_function_structure_entropy_decomposition_determinant.truncation_tendsto_self x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (dist_scaled_configurations_bound Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.top_val).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M)

def canonical_choice (f : ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Λ M := (Λ.Q f)⁻¹ • (construct_twisted_object Λ N z f).mk_step_function_data.martingale_from_chain Λ f

theorem lifted_approx_evaluation (f : ℕ) (s : OnePoint K) : (canonical_choice Λ N z f).ef s = frobenius_twist_evaluation Λ N z s f := by
  rw [canonical_choice, transcendental_extension_transcendental_valuation_approximation_2.scalar_multiplication_commutes_with_evaluation, step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map, frobenius_twist_evaluation]

theorem lifted_approx_is_approximation (f : ℕ) : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N (fun v => approximation_step_frobenius_approximation_convergence Λ f (z v)) (canonical_choice Λ N z f) := by
  classical
  refine matrix_step_filtration_foundations.frobenius_approximation_convergence.descent_of_divisibility_under_iteration f ?_
  have e : Λ.Q f • transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] (canonical_choice Λ N z f) = (construct_twisted_object Λ N z f).mk_step_function_data.martingale_from_chain Λ 0 := transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by
    rw [transcendental_extension_transcendental_valuation_approximation_2.scalar_multiplication_commutes_with_evaluation, matrix_step_filtration_foundations.frobenius_approximation_convergence.iterate_commutes_with_up_evaluation_continuity_cauchy_convergence, lifted_approx_evaluation, frobenius_twist_evaluation, ← mul_smul, mul_inv_cancel₀ (Λ.q_positive f).ne', one_smul,
      Λ.down_up_id_one_point, step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map, Λ.zero_id_frobenius_data_up_down_maps]
  rw [e]
  refine matrix_step_function_data_structure.neg_at_zero _ Λ _ _ (fun v => ((N.image (Λ.punctured_nhdb_image_power f)).equivFin.symm v).1) (fun v => ⟨fun frame_derivative_formula => ?_, ?_⟩)
    (fun v => (one_point_orthogonality_iff_eq _ _).2 rfl) fun v => (approximation_step_scaled_identity ..).symm
  · exact ⟨(N.image (Λ.punctured_nhdb_image_power f)).equivFin ⟨v, frame_derivative_formula⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem evaluation_one_point_matrix_compatibility (c : step_function_structure_matrix_step_filtration_foundations M) (s : OnePoint K) : c.ef (matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations s)) = c.ef (scaled_y0 s) := by
  rcases one_point_matrix_entry_sign s with e | e
  · rw [e]
  · refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).scalar_multiplication_commutes_with_evaluation _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem approximation_avoids_N {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (construct_twisted_object Λ N z f).twisted_all_steps_in_complement (matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations (Λ.punctured_nhdb_image_power f s))) := by
  classical
  have off : (construct_twisted_object Λ N z f).twisted_all_steps_in_complement (scaled_y0 (Λ.punctured_nhdb_image_power f s)) := ⟨pair_s_one_ne_zero _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.punctured_nhdb_image_power f)).equivFin.symm v).2
    exact matrix_step_filtration_foundations.frobenius_approximation_convergence.lambda_map_injective f (e.trans ((one_point_orthogonality_iff_eq _ _).1 h)) ▸ hw⟩
  rcases one_point_matrix_entry_sign (Λ.punctured_nhdb_image_power f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [matrix_step_function_data_structure.valuation_eventually_max, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem height_ratio_inequality (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) :
    inner_product_form (canonical_choice Λ N z f) (c.martingale_from_chain Λ f) / ξ ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s (ξ⁻¹ • frobenius_twist_evaluation Λ N z s f) (c.martingale_from_chain Λ f) := by
  classical
  have card : (N.image (Λ.punctured_nhdb_image_power f)).card = N.card := Finset.card_image_of_injective N (matrix_step_filtration_foundations.frobenius_approximation_convergence.lambda_map_injective f)
  have norm_ratio_bound_special := cocycle_norm_bound_by_scaled_basis (construct_twisted_object Λ N z f) (by convert card ▸ h2) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero)
    (approximation_avoids_N Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [evaluation_one_point_matrix_compatibility] at norm_ratio_bound_special
  rw [canonical_choice, bregman_smul_left, step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements, step_function_structure_matrix_step_filtration_foundations.evaluation_of_transformed_element_integral_step_evaluation_transform, frobenius_twist_evaluation, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.q_positive f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right norm_ratio_bound_special (Λ.Q f).coe_nonneg

theorem approximation_sequence_exists (η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → step_function_structure_matrix_step_filtration_foundations M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).martingale_from_chain Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ of_target _ using fun n : ℕ => η.exists_containment_element η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (of_target n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem limit_height_inequality {h : transcendental_extension_transcendental_valuation_approximation_2 Λ M} (hh : Tendsto (canonical_choice Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : weight_support_and_adic_conditions M} (hx : Tendsto (frobenius_twist_evaluation Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : inner_product_form h η / ξ ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := approximation_sequence_exists Λ η
  have approximation_step_frobenius_approximation_convergence : Tendsto (fun n => ξ⁻¹ • frobenius_twist_evaluation Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × weight_support_and_adic_conditions M => p.1 • p.2) (normed_smul_metric_space.continuous_nnreal_smul.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((matrix_step_filtration_foundations.frobenius_approximation_convergence.inner_product_tendsto (hh.comp hf) hc).div_const _) (matrix_step_filtration_foundations.frobenius_approximation_convergence.ergodic_avg_limit_c s approximation_step_frobenius_approximation_convergence hc)
    fun n => height_ratio_inequality Λ N z h2 hs hξ h0 (f n) (c n)

end frobenius_approximation_convergence
end entropy_decomposition_determinant.probabilistic_independence_bounds
