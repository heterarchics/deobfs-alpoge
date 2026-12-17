module

public import Proofs.root_of_unity_embedding_approximation
import Proofs.step_function_structure

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => chain_threshold_structure.iterated_frobenius K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → bounded_height_hom_structure M) (s : OnePoint K)

theorem eq_under_rank_condition {R : ℕ} (h : ∀ v, is_step_function_matrix_step_filtration_foundations (y v) R) : limit_of_approximation p nd y s = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  have elliptic_curve_axioms : (Λ).Q 0 = 1 := by rw [q_eq_p_pow, pow_zero]
  rw [limit_equals_partial_sum (p := p) (f := 0) (R := R) nd s (by simpa [bounded_by_Q, elliptic_curve_axioms] using h), reduction_map_nonvanishing_coefficient, elliptic_curve_axioms, inv_one, one_smul,
    chain_threshold_structure.zero_id_frobenius_data_up_down_maps]
  exact weighted_sum_embedding_invariance _ _ _ _ (.refl _) (fun v => chain_threshold_structure.zero_id_frobenius_data_up_down_maps _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem invariant_under_embedding_extension {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {y' : Fin k' → bounded_height_hom_structure M} (e : Fin k ↪ Fin k') (hn : ∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : limit_of_approximation p bilinear_form_nondegenerate_on_S y' s = limit_of_approximation p nd y s := by
  have level : approx_with_base_radius Λ bilinear_form_nondegenerate_on_S y' s = approx_with_base_radius Λ nd y s := funext fun f => congrArg _ <|
    weighted_sum_embedding_invariance _ _ _ _ e (fun v => congrArg ((Λ).exists_root_extending_independent_tuple f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, normed_smul_metric_space.norm_smul_zero]
  rw [limit_of_approximation, level, limit_of_approximation]

theorem sum_eval_le_eval_of_sum (u : bounded_height_hom_structure M) : ∑ v, inner_product_def (y v) u ≤ inner_product_def (limit_of_approximation p nd y s) u := by
  have cont : Continuous fun x : bounded_height_hom_structure M => inner_product_def x u := inner_continuous_normed_cone_structure_2.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_z_v p (y v)))
    ((cont.tendsto _).comp (approximation_converges_to_limit p nd y s)) fun f => ?_
  simp only [Function.comp_apply, approximation_step_frobenius_approximation_convergence, approx_with_base_radius, reduction_map_nonvanishing_coefficient, bregman_smul_left, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_sum_seminorm_bound ..) (by positivity)

theorem combined_eq_sum : (limit_of_approximation p nd y s).step_mean = ∑ v, (y v).step_mean := by
  refine tendsto_nhds_unique ((step_function_structure_entropy_decomposition_determinant.continuous_orthogonal_pair_lattice_steps_2.tendsto _).comp (approximation_converges_to_limit p nd y s))
    ((tendsto_finsetSum _ fun v _ => (step_function_structure_entropy_decomposition_determinant.continuous_orthogonal_pair_lattice_steps_2.tendsto _).comp (tendsto_z_v p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, approximation_step_frobenius_approximation_convergence, approx_with_base_radius, reduction_map_nonvanishing_coefficient, step_function_structure_entropy_decomposition_determinant.mass_smul, weighted_sum_degree, Finset.mul_sum]

theorem combined_independent_of_s (s' : OnePoint K) : (limit_of_approximation p nd y s).ad_equiv_t_scalar_action = (limit_of_approximation p nd y s').ad_equiv_t_scalar_action :=
  step_function_structure_entropy_decomposition_determinant.step_val_limit_equality (approximation_converges_to_limit p nd y s) (approximation_converges_to_limit p nd y s') fun f a => by
    simp only [approx_with_base_radius, reduction_map_nonvanishing_coefficient, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero (q_ne_zero_embedding_weighted_sum_approximation Λ f))]
    exact weighted_sum_step_val_independent_of_s ..

theorem combined_monotone_in_y (h : ∀ v, y v ≤ y' v) : limit_of_approximation p nd y s ≤ limit_of_approximation p nd y' s :=
  step_function_structure_entropy_decomposition_determinant.closed_le_relation.mem_of_tendsto ((approximation_converges_to_limit p nd y s).prodMk_nhds (approximation_converges_to_limit p nd y' s))
    (.of_forall fun _ => step_function_structure_entropy_decomposition_determinant.scalar_mul_monotone_in_step_functions _ (weighted_sum_monotone _ _ _ _ _ fun v => step_function_structure_entropy_decomposition_determinant.scalar_mul_monotone_in_step_functions _ (h v)))

theorem combined_eval_linear_in_ranks {f R : ℕ} {w : Fin k → bounded_height_hom_structure M} (h : bounded_by_Q Λ f w R) (q : Fin k → ℤ) :
    limit_of_approximation p nd (fun v => (w v).is_unit_translation (q v / (Λ).Q f)) s = (limit_of_approximation p nd w s).is_unit_translation (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (q_ne_zero_embedding_weighted_sum_approximation Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).is_unit_translation (q v / (Λ).Q f) = ((Λ).Q f • w v).is_unit_translation (q v) := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_commute_orthogonal_pair_lattice_steps (q_ne_zero_embedding_weighted_sum_approximation Λ f), mul_div_cancel₀ _ ne]
  have exists_floor_interval : bounded_by_Q Λ f (fun v => (w v).is_unit_translation (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).is_unit_translation (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [limit_equals_partial_sum nd s exists_floor_interval, limit_equals_partial_sum nd s h, reduction_map_nonvanishing_coefficient, reduction_map_nonvanishing_coefficient, weighted_sum_translation _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(exists_floor_interval v).step_function_truncate, (h v).step_function_truncate, scale], step_function_structure_entropy_decomposition_determinant.scalar_mul_commute_orthogonal_pair_lattice_steps (inv_ne_zero (q_ne_zero_embedding_weighted_sum_approximation Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem floor_mul_over_x_tendsto (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem combined_eval_additive (c : Fin k → ℝ) :
    limit_of_approximation p nd (fun v => (y v).is_unit_translation (c v)) s = (limit_of_approximation p nd y s).is_unit_translation (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (floor_mul_over_x_tendsto (c v)).comp (q_function_tendsto_atTop p)
  refine tendsto_nhds_unique
    (limit_continuous p nd s fun v => step_function_structure_entropy_decomposition_determinant.continuous_orthogonal_pair_lattice_steps_3 (tendsto_z_v p (y v)) (lim v))
    ((step_function_structure_entropy_decomposition_determinant.continuous_orthogonal_pair_lattice_steps_3 (limit_continuous p nd s fun v => tendsto_z_v p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (combined_eval_linear_in_ranks p nd s (bounded_by_Q_base Λ f y) _).symm

theorem combined_fin2_eq_binary_op (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → bounded_height_hom_structure M) : limit_of_approximation p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (approximation_converges_to_limit p nd y s) (((infop_continuous.tendsto (y 0, y 1)).comp
    ((tendsto_z_v p (y 0)).prodMk_nhds (tendsto_z_v p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, approximation_step_frobenius_approximation_convergence, approx_with_base_radius, reduction_map_nonvanishing_coefficient, weighted_sum_fin_two, smul_sup_2]

theorem combined_fin1_eq_identity (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → bounded_height_hom_structure M) : limit_of_approximation p nd y s = y 0 :=
  tendsto_nhds_unique (approximation_converges_to_limit p nd y s) ((tendsto_z_v p (y 0)).congr fun f => by
    simp only [approximation_step_frobenius_approximation_convergence, approx_with_base_radius, reduction_map_nonvanishing_coefficient, weighted_sum_fin_one])

theorem combined_fin0_eq_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → bounded_height_hom_structure M) : limit_of_approximation p nd y s = 0 := by
  rw [eq_under_rank_condition p nd y s (R := 0) (fun v => v.elim0), weighted_sum_fin_zero]

theorem combined_scaling_compatibility {f R : ℕ} {w : Fin k → bounded_height_hom_structure M} (h : bounded_by_Q Λ f w R) (e : ℕ) :
    limit_of_approximation p (nd.trans (v_embedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).exists_root_extending_independent_tuple e s) = (Λ).Q e • limit_of_approximation p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, q_add_mul]
  have exists_floor_interval : bounded_by_Q Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [limit_equals_partial_sum _ _ exists_floor_interval, limit_equals_partial_sum nd s h, ← partial_sum_stable_under_shift nd s h e, reduction_map_nonvanishing_coefficient, reduction_map_nonvanishing_coefficient, q_add_mul, mul_inv, mul_smul, q_smul_inv_smul,
    ← v_add_compose]
  exact congrArg _ (weighted_sum_embedding_invariance _ _ _ _ (.refl _) (fun v => (v_add_compose Λ f e _).symm)
    (fun v => (scale v).trans (by rw [q_add_mul])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem combined_scaling_simplified (e : ℕ) :
    limit_of_approximation p (nd.trans (v_embedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).exists_root_extending_independent_tuple e s) = (Λ).Q e • limit_of_approximation p nd y s := by
  have cont : Continuous fun x : bounded_height_hom_structure M => (Λ).Q e • x :=
    normed_smul_metric_space.continuous_nnreal_smul.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (limit_continuous p _ _ fun v => (cont.tendsto _).comp (tendsto_z_v p (y v)))
    (((cont.tendsto _).comp (limit_continuous p nd s fun v => tendsto_z_v p (y v))).congr fun f =>
      (combined_scaling_compatibility p nd s (bounded_by_Q_base Λ f y) e).symm)

omit [Infinite K] in
theorem as_ring_map (f : ℕ) : (Λ).exists_root_extending_independent_tuple f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [chain_threshold_structure.exists_root_extending_independent_tuple, RingHom.coe_pow]
  rfl

theorem combined_gl_invariance [DecidableEq K] (γ : GL (Fin 2) K) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, bilinear_form_nondegenerate_on_S v = γ • nd v) :
    limit_of_approximation p bilinear_form_nondegenerate_on_S y (γ • s) = limit_of_approximation p nd y s := by
  have level : approx_with_base_radius Λ bilinear_form_nondegenerate_on_S y (γ • s) = approx_with_base_radius Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).exists_root_extending_independent_tuple f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).exists_root_extending_independent_tuple f t := fun t => by
      rw [as_ring_map, OnePoint.map_smul]
    rw [approx_with_base_radius, approx_with_base_radius, reduction_map_nonvanishing_coefficient, reduction_map_nonvanishing_coefficient, root, weighted_sum_GL_invariance (nd.trans (v_embedding Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).exists_root_extending_independent_tuple f) (h v)).trans (root _)]
  rw [limit_of_approximation, level, limit_of_approximation]

theorem combined_commutes_with_module_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) :
    limit_of_approximation p nd (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (y v)) s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (limit_of_approximation p nd y s) := by
  refine tendsto_nhds_unique (approximation_converges_to_limit p nd _ s)
    ((((finite_strict_complete_distance.isometry_is_isometry φ hφ).continuous.tendsto _).comp (approximation_converges_to_limit p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, approx_with_base_radius, reduction_map_nonvanishing_coefficient, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation, ← weighted_sum_natural_transformation]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
