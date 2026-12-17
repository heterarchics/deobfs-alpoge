module

public import Proofs.swap_isometry_equidistant
import Proofs.equiv_addition_rearrangement

@[expose] public section

open Filter Topology
open scoped NNReal
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
open normed_smul_metric_space katet_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' : X} {x : ℕ → X}

theorem pairwise_zero_implies_all_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, sieve_parameter_conditions n n' (x i)) : sieve_parameter_conditions n n' (partial_swap_sum x k) := by
  induction k with
  | zero => exact dist_relation_zero n n'
  | succ k ih => exact sieve_parameter_conditions.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem partial_sum_orthogonal_vanishes (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, sieve_parameter_conditions n n' (x i)) (h0 : ∀ i < k, inner_product_form n (x i) = 0) :
    inner_product_form n (partial_swap_sum x k) = 0 := by
  induction k with
  | zero => exact inner_zero_left_normed_cone_structure_2 n
  | succ k ih =>
    rw [partial_swap_sum, sieve_parameter_conditions.norm_add_distrib o (pairwise_zero_implies_all_zero o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem partial_sum_norm_squared_formula {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, norm_from_origin (x i) = r)
    (h : ∀ i k, i < k → sieve_parameter_conditions (x k) (x' k) (x i) ∧ inner_product_form (x k) (x i) = 0) (k : ℕ) : norm_from_origin (partial_swap_sum x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partial_swap_sum]
  | succ k ih =>
    rw [partial_swap_sum, norm_add_sq_x, ih, hr, dist_symm_normed_cone_structure,
      partial_sum_orthogonal_vanishes (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem partial_sum_add_shift (o : n ⊞₂ n' = 0) (h : ∀ i, sieve_parameter_conditions n n' (x i)) (k : ℕ) :
    partial_swap_sum (fun i => x i ⊞₂ n) k = partial_swap_sum x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partial_swap_sum]
  | succ k ih =>
    have eval_with_bound := pairwise_zero_implies_all_zero o fun i (_ : i < k) => h i
    rw [partial_swap_sum, partial_swap_sum, ih, sieve_parameter_conditions.add_add_comm_cone (dist_zero_scalar_mul o k) o (eval_with_bound.subrelation_scalar_mult k) ((h k).subrelation_scalar_mult k) eval_with_bound (h k)
      ((zero_mem_congruence_set o).smul k), Nat.cast_succ, ← midpoint_smul_add, one_smul]

theorem scaled_partial_sum_linearity (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : iterative_convex_combination (fun i => c • x i) k = c • iterative_convex_combination x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterative_convex_combination, iterative_convex_combination, ih, normed_smul_metric_space.geodesic_smul_compat _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem scaled_shifted_partial_sum_converges (o : n ⊞₂ n' = 0) (h : ∀ i, sieve_parameter_conditions n n' (x i)) {C : ℝ}
    (hC : ∀ k, norm_from_origin (partial_swap_sum x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (iterative_convex_combination fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, iterative_convex_combination (fun i => x i ⊞₂ n) k = n ⊞₂ iterative_convex_combination x k := fun k => by
    rw [cvg_seq_eq_scaled_cesaro, cvg_seq_eq_scaled_cesaro, ← partial_swap_sum_eq_alt, ← partial_swap_sum_eq_alt, partial_sum_add_shift o h, smul_sup_x, add2_comm, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have error_bound_expression_approximation_error_bounds_3_3 : ∀ k, norm_from_origin (iterative_convex_combination x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [partial_swap_sum_succ_formula, norm_smul_normed_cone_structure] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (norm_nonneg_normed_cone_structure_2 _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (iterative_convex_combination fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_self_add_eq_norm, error_bound_expression_approximation_error_bounds_3_3]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (scaled_partial_sum_linearity c _)]
  exact (normed_smul_metric_space.continuous_nnreal_smul.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
