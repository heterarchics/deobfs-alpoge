module

public import Proofs.swap_symmetric_centroid
import Proofs.cotorsion_add_identities

@[expose] public section

open Filter Topology
open scoped NNReal
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
open normed_smul_metric_space katet_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' : X} {x : ℕ → X}

theorem orthogonal_complement_preservation (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, valid_params_probabilistic_independence_bounds n n' (x i)) :
    valid_params_probabilistic_independence_bounds n n' (partial_swap_sum x k) := by
  induction k with
  | zero => exact relation_at_zero n n'
  | succ k ih => exact valid_params_probabilistic_independence_bounds.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem orthogonal_complement_zero_distance (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, valid_params_probabilistic_independence_bounds n n' (x i))
    (h0 : ∀ i < k, fin_sum_inclusion n (x i) = 0) : fin_sum_inclusion n (partial_swap_sum x k) = 0 := by
  induction k with
  | zero => simp [partial_swap_sum]
  | succ k ih =>
    rw [partial_swap_sum, valid_params_probabilistic_independence_bounds.bilinear_addition_formula o (orthogonal_complement_preservation o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem partial_sum_norm_squared {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, p_adic_norm_formula (x i) = r)
    (h : ∀ i k, i < k → valid_params_probabilistic_independence_bounds (x k) (x' k) (x i) ∧ fin_sum_inclusion (x k) (x i) = 0) (k : ℕ) :
    p_adic_norm_formula (partial_swap_sum x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partial_swap_sum]
  | succ k ih =>
    rw [partial_swap_sum, norm_sq_expansion, ih, hr, hermitian_trace_form_symmetric, orthogonal_complement_zero_distance (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem partial_sum_orthogonal_shift (o : n ⊞₂ n' = 0) (h : ∀ i, valid_params_probabilistic_independence_bounds n n' (x i)) (k : ℕ) :
    partial_swap_sum (fun i => x i ⊞₂ n) k = partial_swap_sum x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partial_swap_sum]
  | succ k ih =>
    have hb : valid_params_probabilistic_independence_bounds n n' (partial_swap_sum x k) := orthogonal_complement_preservation o fun i _ => h i
    rw [partial_swap_sum, partial_swap_sum, ih, valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions (antipodal_smul o k) o (hb.relation_smul_left k) ((h k).relation_smul_left k) hb
      (h k) ((zero_mem_congruence_set_proved o).smul k), Nat.cast_succ, ← op_smul_add, one_smul]

theorem scalar_mul_partial_sum (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    iterative_convex_combination (fun i => c • x i) k = c • iterative_convex_combination x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterative_convex_combination, ih, normed_smul_metric_space.geodesic_smul_comm c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem tendsto_scaled_orthogonal_sum (o : n ⊞₂ n' = 0) (h : ∀ i, valid_params_probabilistic_independence_bounds n n' (x i)) {C : ℝ}
    (hC : ∀ k, p_adic_norm_formula (partial_swap_sum x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (iterative_convex_combination fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (iterative_convex_combination (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [avg_eq_smul_midpoint, ← centroid_eq_average, partial_sum_orthogonal_shift o h, box_equivariant, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← midpoint_zero_left n]
    rw [valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra o ((orthogonal_complement_preservation o fun i _ => h i).smul _) (relation_at_zero n n'), ← p_adic_norm_formula, norm_smul_nnreal,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg_normed_cone_structure_3 _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (iterative_convex_combination fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (scalar_mul_partial_sum c _ k).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
