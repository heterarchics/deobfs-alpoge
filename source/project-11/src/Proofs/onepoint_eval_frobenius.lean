module

public import Proofs.probabilistic_independence_bounds_2
import Proofs.weight_shift_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section conjecture_hypothesis_coercions
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def sl3_generators (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def pair_from_finset (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem eval_eq_sum_over_onepoint_images (z : Fin k → M.F) (s : ℤ) :
    morphism_evaluation_at_points p c z s = limit_of_frobenius_twists p (sl3_generators K c) (pair_from_finset c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem mem_onepoint_image_iff {v : OnePoint K} : v ∈ sl3_generators K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [sl3_generators]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem select_at_image_recovers_index (z : Fin k → M.F) (i : Fin k) : pair_from_finset c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [pair_from_finset, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem sum_constant_over_one_points {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ sl3_generators K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem eval_eq_sum_general_weight_onepoint {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : morphism_evaluation_at_points p c z s = limit_of_frobenius_twists p (sl3_generators K c) w ((s : K) : OnePoint K) := by
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨i, rfl⟩ := mem_onepoint_image_iff.1 boolean_component_weight
  exact (select_at_image_recovers_index hc z i).trans (h i).symm

theorem eval_lipschitz_in_z_probabilistic_independence_bounds (z z' : Fin k → M.F) (s : ℤ) : dist (morphism_evaluation_at_points p c z s) (morphism_evaluation_at_points p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (dist_agg_le_sum_dist p (sl3_generators K c) (pair_from_finset c z) (pair_from_finset c z') _).trans_eq ?_
  simp only [sum_constant_over_one_points hc, select_at_image_recovers_index hc]
theorem eval_weight_bound_by_sum (z : Fin k → M.F) (s : ℤ) : norm_from_origin (morphism_evaluation_at_points p c z s) ≤ ∑ v, norm_from_origin (z v) := by
  refine (norm_agg_le_sum_norm p (sl3_generators K c) (pair_from_finset c z) _).trans_eq ?_
  simp only [sum_constant_over_one_points hc, select_at_image_recovers_index hc]
theorem eval_commutes_with_homomorphism {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ S : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S) (z : Fin k → M.F) (s : ℤ) :
    morphism_evaluation_at_points p c (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v)) s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (morphism_evaluation_at_points p c z s) := by
  rw [eval_eq_sum_general_weight_onepoint p hc (w := fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (pair_from_finset c z v)) fun i => by rw [select_at_image_recovers_index hc]]
  exact agg_commutes_with_hom p _ _ _ φ hφ
theorem eval_matches_divisor_function (hM : M.top_val = 1) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hg : ∀ v, D.g v = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations ((c v : K) : OnePoint K)) (s : ℤ) :
    morphism_evaluation_at_points p c D.z s = (D.h hM).support_pair ((s : K), 1) :=
  eq_of_divisor_data_no_bound p (sl3_generators K c) (pair_from_finset c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_onepoint_image_iff)
    (fun v => by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, hg, matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, matrix_step_filtration_foundations.embed_pair_at_index]) fun v => (select_at_image_recovers_index hc _ v).symm
theorem eval_adds_scaled_vector {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') {y : Fin k → M.F} (hy : ∀ v, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : morphism_evaluation_at_points p c (fun v => y v ⊞₂ α • a) s = morphism_evaluation_at_points p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [eval_eq_sum_general_weight_onepoint p hc (w := fun v => pair_from_finset c y v ⊞₂ α • a) fun i => by rw [select_at_image_recovers_index hc],
    shift_linearity_of_construction p _ _ _ h (fun v boolean_component_weight => ?_) fun _ => α, sum_constant_over_one_points hc, eval_eq_sum_over_onepoint_images]
  · simp
  · obtain ⟨i, rfl⟩ := mem_onepoint_image_iff.1 boolean_component_weight
    rw [select_at_image_recovers_index hc]
    exact hy i
end conjecture_hypothesis_coercions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type}
theorem eval_commutes_with_group_action {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : equiv_relabeling_as_monodromy_matrix) (z : Fin k → W.M.F) (s : ℤ) : g • morphism_evaluation_at_points p c z s = morphism_evaluation_at_points p c (fun v => g • z v) s :=
  (eval_commutes_with_homomorphism p hc (W.act.hom g) (W.log_bound_invariant g Unit) z s).symm
theorem eval_preserves_valuation_condition {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : product_finite_type → Γ} {z : Fin k → W.M.F} (hz : ∀ v, stabilizer_of_fixed_point Z (z v)) (s : ℤ) : stabilizer_of_fixed_point Z (morphism_evaluation_at_points p c z s) := fun g hg => by
  rw [eval_commutes_with_group_action hc]
  exact congrArg (morphism_evaluation_at_points p c · s) (funext fun v => hz v g hg)
theorem nat_injective_into_algebraic_closure (hp : 7 ≤ p) : Function.Injective fun i => ((degree_triple i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, degree_triple i ∈ Set.Iio p := fun i => by
    have : degree_triple i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective degree_triple := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem scalar_extraction_from_sum [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (α : ℝ≥0) (s : ℤ) :
    morphism_evaluation_at_points p c (fun v => α • kernel_quotient_path_construction W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • kernel_quotient_path_construction W E ⊞₂ morphism_evaluation_at_points p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.indep_exists_block hi
  simp only [← hB.top, add2_comm (_ • B.top W)]
  exact eval_adds_scaled_vector p hc B.H_dominates_image (fun v => partition_block.transform_vanishes_when_s_zero ((hy v).sqrt_2 hZ')) α s

end entropy_decomposition_determinant.probabilistic_independence_bounds
