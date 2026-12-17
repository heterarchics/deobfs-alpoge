module

public import Proofs.transport_cost_inner_product

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

instance (x y : M.F) : IsFiniteMeasure (difference_measure x y) := by unfold difference_measure; infer_instance

theorem identity_is_Lp2_gaussian (x y : M.F) : MemLp (fun t : ℝ => t) 2 (difference_measure x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((step_function_structure_entropy_decomposition_determinant.fst_memLp2_coupling x y).sub (step_function_structure_entropy_decomposition_determinant.snd_memLp2_coupling x y))

theorem integral_t_sq_eq_dist_sq_quotient_measure_bounds_2 (x y : M.F) : ∫ t, t ^ 2 ∂difference_measure x y = dist x y ^ 2 := by
  rw [step_function_structure_entropy_decomposition_determinant.rep_distance_squared, difference_measure, integral_map (by fun_prop) (by fun_prop)]

theorem measure_real_total_is (x y : M.F) : (difference_measure x y).real Set.univ = M.top_val := by
  rw [difference_measure, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, step_function_structure_entropy_decomposition_determinant.coupling_real_univ_eq_total]
  rfl

theorem integrable_shifted_step_minus_indicator {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_distance_truncation {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem dist_sq_upper_bound_via_tail (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure x y) + 2 * A ^ 2 * M.top_val := by
  have int := integrable_shifted_step_minus_indicator (identity_is_Lp2_gaussian x y) A
  rw [← integral_t_sq_eq_dist_sq_quotient_measure_bounds_2, ← measure_real_total_is x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (identity_is_Lp2_gaussian x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem inner_infop_first_arg {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (V x : X) :
    inner_product_form V (x ⊞₂ V) = inner_product_form V x + inner_product_form V V := by
  have h₁ := dist_sq_formula_geodesic_square_embedding V (V ⊞₂ x)
  rw [dist_self_add_eq_norm, norm_add_sq_x] at h₁
  rw [add2_comm, inner_self_eq_norm_sq_normed_cone_structure_2]
  linarith

theorem le_dist_smul (V x y : M.F) (t : ℝ≥0) : transport_cost_probabilistic_independence_bounds V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem le_dist_unscaled (V x y : M.F) : transport_cost_probabilistic_independence_bounds V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using le_dist_smul V x y 1

theorem eq_dist_under_additivity {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') : transport_cost_probabilistic_independence_bounds V u u' = dist u u' := by
  simp only [transport_cost_probabilistic_independence_bounds, quotient_dist_eq_when_additive V u u' h, ciInf_const]

theorem shifted_eq_dist {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') :
    transport_cost_probabilistic_independence_bounds V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← translation_additivity, one_smul]
  simp only [transport_cost_probabilistic_independence_bounds, shift, quotient_dist_eq_when_additive V u u' h, ciInf_const]

theorem V_x_V_eq_dist (V x : M.F) : transport_cost_probabilistic_independence_bounds V x V = dist x V := eq_dist_under_additivity (inner_infop_first_arg V x)

theorem measure_shift_eq_measure_zero (V u : M.F) : difference_measure (u ⊞₂ V) V = difference_measure u 0 := by
  simpa only [midpoint_zero_left] using difference_measure_translation_invariance V u 0 (by simp)

theorem difference_bound_quotient_measure_bounds (V x u : M.F) :
    inner_product_form x u - inner_product_form V u ≤ (dist x V ^ 2 + norm_from_origin u ^ 2 - transport_cost_probabilistic_independence_bounds V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (seminorm_nonneg_probabilistic_independence_bounds V x (u ⊞₂ V)) (seminorm_le_dist V x (u ⊞₂ V)) 2
  rw [dist_sq_formula_geodesic_square_embedding, norm_add_sq_x] at h₁
  have h₂ := inner_add_le_right x u V
  rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure V u]
  linarith

theorem parallelogram_law_under_decomposition {V x y z : M.F} (h : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := quotient_dist_eq_when_additive V z V (inner_infop_first_arg V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using midpoint_smul_add 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure _ V, h, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding,
    dist_symm_normed_cone_structure x V, dist_symm_normed_cone_structure y V]
  push_cast
  ring

theorem z_x_le_dist_y_V {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : transport_cost_probabilistic_independence_bounds V z x ≤ dist y V := by
  refine (le_dist_unscaled V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using shift_isometry x y x V

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
