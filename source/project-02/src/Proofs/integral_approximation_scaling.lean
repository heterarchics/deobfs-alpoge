module

public import Proofs.ultraproduct_convergence
public import Proofs.lax_step_function_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem scaled_rhs_eval_eq_smul [DecidableEq (OnePoint K)] {M : finite_strict_complete_distance.{0} K} (w : OnePoint K → weight_support_and_adic_conditions M) (e : ℕ) :
    limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • limit_of_frobenius_twists p (N.image (punctured_nhdb_image_power p e)) (fun v => w ((chain_threshold_structure.iterated_frobenius K p).up e v)) (punctured_nhdb_image_power p e s) := by
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := agg_scaled_by_prime_power p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem approx_close_to_combined {M : finite_strict_complete_distance.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • step_function_truncate R (Q • x.is_unit_dilation A)) ≤ dist x (x.is_unit_dilation A) + (Q⁻¹ : ℝ≥0) * √M.top_val := by
  refine (dist_triangle _ (x.is_unit_dilation A) _).trans (add_le_add le_rfl ?_)
  have exists_bounded : (Q • x.is_unit_dilation A).bounded_support_step (R : ℝ≥0) := ((step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.is_unit_dilation A = Q⁻¹ • Q • x.is_unit_dilation A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [step_function_truncate, exists_bounded.scale_by_idempotent]
  nth_rw 1 [e]
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem support_bound_low {M : finite_strict_complete_distance.{0} K} {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) : x.bounded_support_step (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K} {U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → weight_support_and_adic_conditions M'} {R : ℕ}

theorem integral_preserves_approximation (hw : ∀ v ∈ N, ∀ i, is_step_function_matrix_step_filtration_foundations (w v i) R) (hy : ∀ v ∈ N, limit_structure U (w v) (y v)) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => w v i) s) (limit_of_frobenius_twists p N y s) := by
  have int : ∀ v ∈ N, is_step_function_matrix_step_filtration_foundations (y v) R := fun v frame_derivative_formula => (hy v frame_derivative_formula).scaling_preserves_degree (hw v frame_derivative_formula)
  rw [eq_of_bounded_valuation p N y s int, funext fun i => eq_of_bounded_valuation p N (fun v => w v i) s fun v frame_derivative_formula => hw v frame_derivative_formula i]
  refine limit_from_step_agreement (ultrafilter_preserves_step_on_pair (D := fun i => construct_structured_object_probabilistic_independence_bounds N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (pair_s_one_ne_zero s))
  have frame_derivative_formula := (N.equivFin.symm v).2
  simp only [construct_structured_object_probabilistic_independence_bounds, fun i => (hw _ frame_derivative_formula i).step_function_truncate, (int _ frame_derivative_formula).step_function_truncate]
  exact (hy _ frame_derivative_formula).limit_step_equality (hw _ frame_derivative_formula) a

theorem integral_preserves_scaled_approximation (hw : ∀ v ∈ N, ∀ i, is_step_function_matrix_step_filtration_foundations (w v i) R) (hy : ∀ v ∈ N, limit_structure U (w v) (y v)) (e : ℕ) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (punctured_nhdb_image_power p e), (chain_threshold_structure.iterated_frobenius K p).up e v ∈ N := fun v frame_derivative_formula => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 frame_derivative_formula
    rwa [chain_threshold_structure.up_down_id_one_point]
  simp only [scaled_rhs_eval_eq_smul]
  exact (integral_preserves_approximation p _ _ (fun v frame_derivative_formula => hw _ (mem v frame_derivative_formula)) fun v frame_derivative_formula => hy _ (mem v frame_derivative_formula)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem exists_approximating_sequence_for_embedding {C : ℝ} (hC : ∀ i, (M i).top_val ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, is_step_function_matrix_step_filtration_foundations (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := finite_family_approximation_matrix_step_filtration_foundations_2 N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => step_function_truncate _ ((p : ℝ≥0) ^ e • (x v i).is_unit_dilation A),
    fun v i => exists_bounded_of_nat _ _, hA.mono fun i hi v frame_derivative_formula => (approx_close_to_combined _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).top_val ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v frame_derivative_formula]

end entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
