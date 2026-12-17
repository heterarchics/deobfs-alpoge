module

public import Proofs.divisibility_growth_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

structure isometry_2 {X Y : Type*} [normed_lattice_class X] [MetricSpace Y] [normed_smul_metric_space Y] (ι : X → Y) : Prop where
  fin_sum_inclusion : ∀ x z, normed_smul_metric_space.fin_sum_inclusion (ι x) (ι z) = fin_sum_inclusion x z

namespace isometry_2
variable {X Y : Type*} [normed_lattice_class X] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {ι : X → Y}
  (h : isometry_2 ι)
include h

omit [katet_metric_space Y] in
theorem norm_sq_of_G_eq_j_times_v (x : X) : normed_smul_metric_space.p_adic_norm_formula (ι x) ^ 2 = normed_lattice_class.fin_sum_inclusion x x := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, h.fin_sum_inclusion]
omit [katet_metric_space Y] in
theorem p_adic_norm_formula (x : X) : normed_smul_metric_space.p_adic_norm_formula (ι x) = p_adic_norm_formula x := by
  rw [← sq_eq_sq₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) dist_nonneg, h.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v]
omit [katet_metric_space Y] in
theorem preserves_distance_isometry_preservation (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_lattice_class.integral_distance_squared_formula, h.norm_sq_of_G_eq_j_times_v,
    h.norm_sq_of_G_eq_j_times_v, h.fin_sum_inclusion]
omit [katet_metric_space Y] in
theorem integrable_zero_2 : ι 0 = 0 := by
  rw [← normed_smul_metric_space.norm_eq_zero_iff_normed_cone_structure, h.p_adic_norm_formula]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  simp only [mul_pow, h.norm_sq_of_G_eq_j_times_v, h.fin_sum_inclusion, normed_lattice_class.bracket_group_invariant, normed_lattice_class.inner_smul_right_inner_product_identities_2_3]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have shift_two : normed_smul_metric_space.p_adic_norm_formula (ι x ⊞₂ ι z) ^ 2 = normed_lattice_class.fin_sum_inclusion (x ⊞ z) (x ⊞ z) := by
    rw [normed_smul_metric_space.norm_sq_expansion, h.norm_sq_of_G_eq_j_times_v, h.norm_sq_of_G_eq_j_times_v, h.fin_sum_inclusion, normed_lattice_class.box_inner_product]
  refine normed_smul_metric_space.op_characterization ?_ ?_
  · exact (sq_le_sq₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)).1 (by rw [shift_two, h.norm_sq_of_G_eq_j_times_v])
  · rw [shift_two, h.fin_sum_inclusion, h.fin_sum_inclusion]
    linarith [normed_lattice_class.subadditivity x x z, normed_lattice_class.subadditivity z x z, normed_lattice_class.box_inner_product x z,
      normed_lattice_class.hermitian_trace_form_symmetric (x ⊞ z) x, normed_lattice_class.hermitian_trace_form_symmetric (x ⊞ z) z, normed_lattice_class.hermitian_trace_form_symmetric z x]
end isometry_2

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {u : ℕ → ℕ} (P : S.d.ultrafilter_limit_structure_height_and_prime_bounds R.U u S.lam)

theorem cls_distance_eq_base_distance {x z : S.weighted_l1_ball} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.structure_lt_m y x) (h' : S.structure_lt_m y' z)
    (sl : S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y) (sl' : S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.lift_distance_convergence h')
  simpa using P.scaled_distance_convergence _ y y' 1 (monotonicity_and_action_preservation.bound_monotonicity_monotonicity_and_action_preservation sl (le_max_left c c'))
    (monotonicity_and_action_preservation.bound_monotonicity_monotonicity_and_action_preservation sl' (le_max_right c c'))
theorem exists_isometric_cls_embedding : ∃ ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏, isometry_2 ι ∧ (∀ x, (ι x).is_rat_of = ι x) ∧
    ∀ (x : S.X) c y, S.structure_lt_m y x.1 → S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.bounded_on a
  have ex : ∀ d : D, ∃ c y, S.structure_lt_m y d.1.1 ∧ S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := pair_approximation_same_bound d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq group_action_jet_smoothness using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    cls_distance_eq_base_distance P (hq d) (hq d') (group_action_jet_smoothness d) (group_action_jet_smoothness d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.union_of_sets_is_dense.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.structure_lt_m y x.1 → S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, approximation_implies_membership hy sl⟩).trans
      (dist_eq_zero.1 ((cls_distance_eq_base_distance P (hq _) hy (group_action_jet_smoothness _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine continuous_pair_functions_agree (f := fun w : S.X × S.X => normed_smul_metric_space.fin_sum_inclusion (ι w.1) (ι w.2)) ?_
      normed_lattice_class.continuous_inner_product_identities_2 ?_ x z
    · exact normed_smul_metric_space.continuous_inner_product_identities_2.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.inner_product_convergence_lattice_data_construction c y y' sl sl') (hy.binary_op_continuous hy')
  · have hm : (ι x).step_mean = 0 := by
      refine continuous_functions_agree (f := fun w => (ι w).step_mean) ?_ continuous_const ?_ x
      · exact (normed_smul_metric_space.continuous_inner_product_identities_2.comp (continuous_const.prodMk hc)).congr fun w =>
          (step_function_structure_entropy_decomposition_determinant.pairing_const_left 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.norm_convergence c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, hm, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
