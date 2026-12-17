module
public import Proofs.ultrafilter_limit_convergence
public import Proofs.lax_step_monotonicity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem finer_sum_scaling [DecidableEq (OnePoint K)] {M : finite_strict_complete_distance.{0} K} (w : OnePoint K → filtration_structure_filtration_weight_decomposition M) (e : ℕ) :
    limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • limit_of_frobenius_twists p (N.image (factorization_exponent_stability_result p e)) (fun v => w ((chain_threshold_structure.main_conclusion_under_induction K p).up e v)) (factorization_exponent_stability_result p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := sum_scaling p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem dist_rounding_error {M : finite_strict_complete_distance.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • trunc_id_of_bounded R (Q • x.is_rat_trunc A)) ≤ dist x (x.is_rat_trunc A) + (Q⁻¹ : ℝ≥0) * √M.lift_sum_formula := by
  have hz : (Q • x.is_rat_trunc A).bounded_support_step ((R : ℝ≥0) : ℝ) :=
    ((step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.is_rat_trunc A) (trunc_id_of_bounded R (Q • x.is_rat_trunc A)) ≤ √M.lift_sum_formula := by
    simpa [trunc_id_of_bounded, hz.norm_bound_idempotent, finite_strict_complete_distance.val_eq_M_val] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos (Q • x.is_rat_trunc A)
  have hd : dist (x.is_rat_trunc A) (Q⁻¹ • trunc_id_of_bounded R (Q • x.is_rat_trunc A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.is_rat_trunc A) (trunc_id_of_bounded R (Q • x.is_rat_trunc A)) := by
    rw [← normed_smul_metric_space.dist_smul_nnreal, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.is_rat_trunc A) + dist (x.is_rat_trunc A) (Q⁻¹ • trunc_id_of_bounded R (Q • x.is_rat_trunc A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem bounded_implies_integral_scaling_and_lax_approximation {M : finite_strict_complete_distance.{0} K} {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) : x.bounded_support_step (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K} {U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → filtration_structure_filtration_weight_decomposition M'} {R : ℕ}

theorem sum_preserves_approximation_integral_scaling_and_lax_approximation (hw : ∀ v ∈ N, ∀ i, is_step_function_matrix_step_filtration_foundations (w v i) R) (hy : ∀ v ∈ N, limit_structure U (w v) (y v)) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => w v i) s) (limit_of_frobenius_twists p N y s) := by
  have hyR : ∀ v ∈ N, is_step_function_matrix_step_filtration_foundations (y v) R := fun v boolean_component_weight => (hy v boolean_component_weight).eval_point_bounded_by_kR (hw v boolean_component_weight)
  have e1 : ∀ i, limit_of_frobenius_twists p N (fun v => w v i) s = evaluate_at_onepoint N (fun v => w v i) R s :=
    fun i => zeta_equals_partial_zeta_bounded p N _ s fun v boolean_component_weight => hw v boolean_component_weight i
  refine step_congruence_implies_limit fun a => ?_
  simp only [e1, zeta_equals_partial_zeta_bounded p N y s hyR]
  refine ulimita_preserves_step (D := fun i => construct_structured_object_probabilistic_independence_bounds N (fun v => w v i) R) (D' := construct_structured_object_probabilistic_independence_bounds N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (one_point_coord_nonzero s) a
  have boolean_component_weight := (N.equivFin.symm v).2
  have e2 : ∀ i, trunc_id_of_bounded R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ boolean_component_weight i).trunc_id_of_bounded
  show (U.zmod_char_group_homomorphism fun i => (trunc_id_of_bounded R (w (N.equivFin.symm v).1 i)).step b) = (trunc_id_of_bounded R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ boolean_component_weight).trunc_id_of_bounded]
  exact (hy _ boolean_component_weight).step_of_ultralimit_formula (hw _ boolean_component_weight) b

theorem scaled_sum_approximation (hw : ∀ v ∈ N, ∀ i, is_step_function_matrix_step_filtration_foundations (w v i) R) (hy : ∀ v ∈ N, limit_structure U (w v) (y v)) (e : ℕ) :
    limit_structure U (fun i => limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (limit_of_frobenius_twists p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [finer_sum_scaling]
  refine limit_structure.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine sum_preserves_approximation_integral_scaling_and_lax_approximation p _ _ (w := fun v => w ((chain_threshold_structure.main_conclusion_under_induction K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [chain_threshold_structure.up_then_down_is_id] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [chain_threshold_structure.up_then_down_is_id] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem field_large_sieve_bound_2 {C : ℝ} (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, ultrafilter_approximable 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, is_step_function_matrix_step_filtration_foundations (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := finite_family_approximation_matrix_step_filtration_foundations_3 N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => trunc_id_of_bounded _ (((p : ℝ≥0) ^ e) • (x v i).is_rat_trunc A),
    fun v i => trunc_satisfies_bound _ _, ?_⟩
  filter_upwards [hA] with i hi v boolean_component_weight
  refine (dist_rounding_error _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v boolean_component_weight, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
