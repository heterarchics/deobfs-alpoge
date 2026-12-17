module

public import Proofs.projection_distance_preservation
public import Proofs.ultrafilter_limit_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem tendsto_inner_diff_zero {M : finite_strict_complete_distance.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, p_adic_norm_formula (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => fin_sum_inclusion (y n) (u n) - fin_sum_inclusion (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := inner_mixed_difference_bound (y n) 0 (u n) v
  have h₂ := inner_mixed_difference_bound (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [zero_cone_shift_subtraction_properties, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section step_function_is_staircase
variable {M : finite_strict_complete_distance.{0} K} {b b' : M.F} {c : ℕ → matrix_step_filtration_foundations.pair_with_step_bound M}
  (hc : ∀ n, cell_structure b b' (n + 1) (c n))
include hc
theorem inverse_n_smul_z_tendsto_b :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have grow_function := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.lift_sum_formula)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity b).comp grow_function))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).limit_is_lipschitz n.succ_ne_zero) lim
theorem tendsto_pair_of_convergent_maps (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (x : M.F) :
    Tendsto (fun n => fin_sum_inclusion ((c n).map_gen_x.to_module_map x) b) atTop (𝓝 (fin_sum_inclusion x b)) ∧
      Tendsto (fun n => fin_sum_inclusion ((c n).map_gen_x.to_module_map x) b') atTop (𝓝 (-fin_sum_inclusion x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (inverse_n_smul_z_tendsto_b hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((inverse_n_smul_z_tendsto_b hc).congr fun n => ((hc n).dist_le' h).symm)
  have extract_witness_from_existential_bounded_field_degree_framework n : p_adic_norm_formula ((c n).map_gen_x.to_module_map x) ≤ p_adic_norm_formula x := ((c n).map_gen_x.determinant_preserves_norm x).le
  have sum n := ((c n).weight_inverse_exists.bilinear_form_tau_equivalence _).1 (proj_is_pred (c n) x)
  have Z_satisfies_relation := (tendsto_inner_diff_zero (y := fun _ => x) (fun _ => le_rfl) hw).add_const (fin_sum_inclusion x b)
  simp only [sub_add_cancel, zero_add] at Z_satisfies_relation
  have l₁ := Z_satisfies_relation.sub (tendsto_inner_diff_zero extract_witness_from_existential_bounded_field_degree_framework hw)
  have l₂ := Z_satisfies_relation.neg.sub (tendsto_inner_diff_zero extract_witness_from_existential_bounded_field_degree_framework hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [inner_smul_right_normed_cone_structure, eq_neg_of_add_eq_zero_right (sum n), (c n).isometry_preserves_dist_via_between] <;> ring
theorem dist_bound_by_approximation (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') {N : finite_strict_complete_distance.{0} K} {g : finite_strict_complete_distance.chain_transfer_class M N} {V' : N.F}
    (hg : finite_strict_complete_distance.asymptotic_cone_structure g b V') (n : ℕ) (x y : M.F) :
    dist (g.to_module_map x) (g.to_module_map y) ≤ dist ((c n).map_gen_x.to_module_map x) ((c n).map_gen_x.to_module_map y) := by
  have weight_inverse_exists := isometry_preserves_eq_dist g h (by rw [hermitian_trace_form_symmetric, hg.invariant_2, hermitian_trace_form_symmetric])
  have joint_condition_transfer z : g.to_module_map ((c n).map_gen_x.to_module_map z) = g.to_module_map z := (hc n).equiv_fixes_projection n.succ_ne_zero g weight_inverse_exists
    (hg.invariant_2 z).le (equivalence_uniqueness_isometry_step_approximation hg.weight_inverse_exists weight_inverse_exists (hg.transitive_via b') ▸ hg.transitive_via z)
  simpa [joint_condition_transfer] using g.determinant_lipschitz_one.dist_le_mul ((c n).map_gen_x.to_module_map x) ((c n).map_gen_x.to_module_map y)

end step_function_is_staircase

theorem metric_extension_criterion {M N P : finite_strict_complete_distance.{0} K} {g : finite_strict_complete_distance.chain_transfer_class M N} {D : finite_strict_complete_distance.chain_transfer_class M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : finite_strict_complete_distance.asymptotic_cone_structure g V V') (weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map V) W)
    (transitive_via : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (D.to_module_map V) W (D.to_module_map x)) (invariant_2 : ∀ x, fin_sum_inclusion (D.to_module_map x) (D.to_module_map V) = fin_sum_inclusion x V)
    (le : ∀ x y, dist (g.to_module_map x) (g.to_module_map y) ≤ dist (D.to_module_map x) (D.to_module_map y)) :
    finite_strict_complete_distance.asymptotic_cone_structure D V W := by
  have shift (t : ℝ≥0) z : D.to_module_map (z ⊞₂ t • V) = D.to_module_map z ⊞₂ t • D.to_module_map V := by
    rw [D.equivariant_map_additive, D.equivariant_map_smul]
    rw [D.equivariant_map_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, invariant_2]
  have ge x y : dist (D.to_module_map x) (D.to_module_map y) ≤ dist (g.to_module_map x) (g.to_module_map y) := by
    refine hg.embedding_distance_formula_quotient_embedding_isometry x y ▸ le_ciInf fun t => ?_
    rw [← (weight_inverse_exists.smul t).shift_preserves_distance_orthogonal_shift_algebra (weight_inverse_exists.mirror_smul_pair (transitive_via x) t) (weight_inverse_exists.mirror_smul_pair (transitive_via y) t),
      ← shift, ← shift]
    simpa using D.determinant_lipschitz_one.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨weight_inverse_exists, transitive_via, invariant_2, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem extension_of_fixed_pair (S : partial_rref_form K G) (b b' : S.src.M.F) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.d.to_module_map b) (S.d.to_module_map b'))
    (hb : ∀ g, S.src.a.to_module_map g b = b) (hb' : ∀ g, S.src.a.to_module_map g b' = b') :
    ∃ (T : partial_rref_form K G) (E : Ext S T) (c : equivariant_matroid_morphism S.src.a T.src.a),
      finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class b (E.i.to_module_map b') ∧ (∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' x → c.to_module_map x = E.i.to_module_map x) ∧
      ∀ x, fin_sum_inclusion (S.d.to_module_map x) (S.d.to_module_map b) ≤ fin_sum_inclusion x b → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.d.to_module_map b) (S.d.to_module_map b') (S.d.to_module_map x) →
        T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (S.d.to_module_map x) := by
  have base_result_concludes_main_package := relation_reflects_under_embedding S.d.tochain_transfer_class h
  choose c hc using fun n : ℕ => exists_intermediate_for_distinct base_result_concludes_main_package n.succ_ne_zero
  have hyperfilter_cofinite_eventually_ge := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrafilter_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.lift_sum_formula = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, h_filter_eq⟩ := E.U.exists_ultra_limit_morphism one Set.univ univ_mem fun n _ => (c n).map_gen_x
  have lim x := h_filter_eq x _ fun _ _ => rfl
  have phi_from_scaled x (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' x) : D.to_module_map x = E.i.to_module_map x := by
    rw [(lim x).2, E.extension_source_morphism_eval_is_limit]
    exact congrArg _ (funext fun n => projection_fixes_separated_point (c n) ((hc n).transitive_via x hx))
  have h_eval_bound_3 := phi_from_scaled b base_result_concludes_main_package.mirror_point_n
  have hermitian_form_bilinearity x : fin_sum_inclusion (D.to_module_map x) (E.i.to_module_map b) = fin_sum_inclusion x b ∧ fin_sum_inclusion (D.to_module_map x) (E.i.to_module_map b') = -fin_sum_inclusion x b := by
    have l := tendsto_pair_of_convergent_maps hc base_result_concludes_main_package x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left hyperfilter_cofinite_eventually_ge),
      tendsto_nhds_unique ?_ (l.2.mono_left hyperfilter_cofinite_eventually_ge)⟩ <;>
      rw [(lim x).2, E.extension_source_morphism_eval_is_limit] <;> exact E.U.binary_op_continuous one (lim x).1 (stewart_theorem_identity.const _)
  obtain ⟨N, g, V', hg⟩ := finite_strict_complete_distance.approximation_embedding_existence S.src.M b
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map b) (E.i.to_module_map b') := h_eval_bound_3 ▸ (map_preserves_relation_matroid_filtration_valuation _ _).2 base_result_concludes_main_package
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    metric_extension_criterion hg weight_inverse_exists (fun x => (weight_inverse_exists.bilinear_form_tau_equivalence _).2 ?_) (fun x => h_eval_bound_3 ▸ (hermitian_form_bilinearity x).1)
      (fun x y => ?_), phi_from_scaled, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).group_action_fixes_z base_result_concludes_main_package _ g (hb g) (hb' g)
    exact group_action_commutes_with_pow _ _ g fix.1 fix.2 ι A
  · rw [h_eval_bound_3, (hermitian_form_bilinearity x).1, (hermitian_form_bilinearity x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.lift_distance_convergence one (lim x).1 (lim y).1)
      (.of_forall fun n => dist_bound_by_approximation hc base_result_concludes_main_package hg n x y)
  · show T.d.to_module_map (D.to_module_map x) = _
    rw [(lim x).2, E.distance_commutes_with_ultrafilter_limit (lim x).1, E.extension_target_morphism_eval_is_limit]
    exact congrArg _ (funext fun n => (hc n).equiv_fixes_projection n.succ_ne_zero S.d.tochain_transfer_class h hip hk)
theorem orbit_fixed_point_extension (O : equivariant_module K G) (V : O.M.F) (hV : ∀ g, O.a.to_module_map g V = V) :
    ∃ (O' : equivariant_module K G) (c : equivariant_matroid_morphism O.a O'.a) (V' : O'.M.F),
      finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class V V' ∧ ∀ g, O'.a.to_module_map g V' = V' := by
  obtain ⟨N, d, V', a', to_onnf_abbrev, r_equivariance_under_sl2z, fix, -⟩ := finite_strict_complete_distance.group_action_embedding_existence O.M V ⟨O.a.togroup_action_on_matroid, O.a.theta_log_map⟩ hV
  exact ⟨⟨N, ⟨a'.togroup_action_on_matroid, a'.theta_log_map⟩, (isometry_preserves_probabilistic_independence_bounds_2 d).trans O.one⟩, ⟨d, r_equivariance_under_sl2z⟩, V', to_onnf_abbrev, fix⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
