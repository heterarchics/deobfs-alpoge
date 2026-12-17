module

public import Proofs.shifted_distance_inner_product

import Proofs.step_function_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem max_abs_minus_A_sq_bound_quotient_measure_bounds (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem t_sq_bound_via_max (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem dist_sq_expansion_via_norm_and_inner (a b : M.F) : dist a b ^ 2 = p_adic_norm_formula a ^ 2 + p_adic_norm_formula b ^ 2 - 2 * fin_sum_inclusion a b := by
  unfold fin_sum_inclusion; ring

instance (x y : M.F) : IsFiniteMeasure (difference_measure x y) := by unfold difference_measure; infer_instance

theorem identity_mem_lp2_geodesic_measure (x y : M.F) : MemLp (fun t : ℝ => t) 2 (difference_measure x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure x y).sub (step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure x y))

theorem integral_t_sq_eq_dist_sq_quotient_measure_bounds_3 (x y : M.F) : ∫ t, t ^ 2 ∂difference_measure x y = dist x y ^ 2 := by
  rw [difference_measure, integral_map (by fun_prop) (by fun_prop), step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula]

theorem geodesic_measure_total_mass (x y : M.F) : (difference_measure x y).real Set.univ = M.lift_sum_formula := by
  rw [difference_measure, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, step_function_structure_entropy_decomposition_determinant.product_measure_real_univ_eq_base]; rfl

theorem integrability_of_shifted_cdf_minus_indicator {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact max_abs_minus_A_sq_bound_quotient_measure_bounds t A)

theorem tendsto_dist_to_ball {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem dist_sq_bound_via_truncated_integral (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure x y) + 2 * A ^ 2 * M.lift_sum_formula := by
  have hint := integrability_of_shifted_cdf_minus_indicator (identity_mem_lp2_geodesic_measure x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (identity_mem_lp2_geodesic_measure x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => t_sq_bound_via_max t A
  simp only [Pi.add_apply] at this
  rw [integral_t_sq_eq_dist_sq_quotient_measure_bounds_3, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, geodesic_measure_total_mass] at this; linarith

theorem inner_op_left {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (V x : X) :
    fin_sum_inclusion V (x ⊞₂ V) = fin_sum_inclusion V x + fin_sum_inclusion V V := by
  rw [op_commutativity x V]; unfold fin_sum_inclusion; rw [dist_op_right, norm_sq_expansion, dist_self]; unfold fin_sum_inclusion; ring

theorem busemann_def_scaled_geodesic (V x y : M.F) (t : ℝ≥0) : shifted_distance_infimum V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem busemann_def_unit_geodesic (V x y : M.F) : shifted_distance_infimum V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using busemann_def_scaled_geodesic V x y 1

theorem busemann_eq_dist_under_additivity {V u u' : M.F} (h : fin_sum_inclusion V (u ⊞₂ u') = fin_sum_inclusion V u + fin_sum_inclusion V u') :
    shifted_distance_infimum V u u' = dist u u' := by
  unfold shifted_distance_infimum; simp_rw [finite_strict_complete_distance.dist_invariant_under_translation_matroid_filtration_valuation h]; exact ciInf_const

theorem busemann_shift_eq_dist_under_additivity {V u u' : M.F} (h : fin_sum_inclusion V (u ⊞₂ u') = fin_sum_inclusion V u + fin_sum_inclusion V u') :
    shifted_distance_infimum V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold shifted_distance_infimum
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using add_smul_iterate w V 1 t, finite_strict_complete_distance.dist_invariant_under_translation_matroid_filtration_valuation h]
  exact ciInf_const

theorem V_x_V_eq_dist (V x : M.F) : shifted_distance_infimum V x V = dist x V := busemann_eq_dist_under_additivity (inner_op_left V x)

theorem geodesic_measure_translation_invariance (V u : M.F) : difference_measure (u ⊞₂ V) V = difference_measure u 0 := by
  have h0 : step_function_structure_entropy_decomposition_determinant.joint_step_measure u (0 : M.F) = (step_function_structure_entropy_decomposition_determinant.measure_m_equals_opaque_constant u).map (fun a => (a, (0 : ℝ))) :=
    step_function_convergence.step_function_map_characterization measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  unfold difference_measure
  rw [op_commutativity u V, step_function_structure_entropy_decomposition_determinant.joint_measure_swap V (V ⊞₂ u), step_function_structure_entropy_decomposition_determinant.coupling_with_convolution, h0, ← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem busemann_difference_inequality (V x u : M.F) :
    fin_sum_inclusion x u - fin_sum_inclusion V u ≤ (dist x V ^ 2 + p_adic_norm_formula u ^ 2 - shifted_distance_infimum V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (busemann_nonneg V x (u ⊞₂ V)) (busemann_le_dist V x (u ⊞₂ V)) 2
  linarith [dist_sq_expansion_via_norm_and_inner x (u ⊞₂ V), dist_sq_expansion_via_norm_and_inner x V, norm_sq_expansion u V, normed_smul_metric_space.additive_pairing x u V, hermitian_trace_form_symmetric V u]

theorem parallelogram_law_busemann {V x y z : M.F} (h : fin_sum_inclusion V (x ⊞₂ y) = fin_sum_inclusion V x + fin_sum_inclusion V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := finite_strict_complete_distance.dist_invariant_under_translation_matroid_filtration_valuation (inner_op_left V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using op_smul_add (1 : ℝ≥0) 1 V] at h1
  rw [← h1, dist_sq_expansion_via_norm_and_inner, dist_sq_expansion_via_norm_and_inner x V, dist_sq_expansion_via_norm_and_inner y V, dist_sq_expansion_via_norm_and_inner x y, norm_sq_expansion, ← norm_sq_eq_sq_norm ((2 : ℝ≥0) • V), bracket_group_invariant,
    inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, hermitian_trace_form_symmetric (x ⊞₂ y) V, h, hermitian_trace_form_symmetric x V, hermitian_trace_form_symmetric y V]
  push_cast; ring

theorem busemann_bound_under_decomposition {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : shifted_distance_infimum V z x ≤ dist y V :=
  (busemann_def_unit_geodesic V z x).trans (by rw [← e]; simpa using shift_preserves_distance_orthogonal_shift_algebra x y x V)

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
