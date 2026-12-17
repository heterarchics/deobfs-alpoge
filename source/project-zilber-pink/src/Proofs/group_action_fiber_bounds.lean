module
public import Proofs.projection_integrability

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.difference_operator_inequalities
open additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone.cone_convolution_energy

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem smul_eq_hom_action (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) :
    g • y = finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (fun A => W.log_bound_invariant g Unit A) y := by
  show W.map_submodule_by_linear g y = _
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [finite_strict_complete_distance.isometry_step_commutes, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]

omit [W.IsDense] in
private theorem smul_commutes_with_onepoint_function (g : equiv_relabeling_as_monodromy_matrix) (N' : Finset (OnePoint (positive_valuation_set p))) (z : OnePoint (positive_valuation_set p) → W.M.F)
    (s : OnePoint (positive_valuation_set p)) : g • limit_of_frobenius_twists p N' z s = limit_of_frobenius_twists p N' (fun v => g • z v) s := by
  simp only [smul_eq_hom_action]
  rw [commorphism_preserves_weighted_sum]

omit [W.IsDense] in
private theorem group_action_preserves_addition (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.action_preserves_addition_admissible_group_action g x y

omit [W.IsDense] in
private theorem group_action_commutes_scalar_mult (g : equiv_relabeling_as_monodromy_matrix) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.action_commutes_with_smul g c x

omit [W.IsDense] in
private theorem fiber_map_transfer_inequality (hn : 1 ≤ n) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') : cone_relation E₁ E₂ w (one_point_linear_combo E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := proper_analytic_action_data.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := proper_analytic_action_data.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, distribution_concentration_property p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [teichmuller_zero_is_cast, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, distribution_concentration_property p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have moller_column_decomposition : distribution_concentration_property p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [teichmuller_zero_is_cast, map_one]
  have moller_character_formula : distribution_concentration_property p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [teichmuller_zero_is_cast, map_zero]
  refine ⟨Matrix.of ![one_point_linear_combo (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [isUnit_iff_coeff_zero_ne, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [linear_combination_of_evaluations, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), distribution_concentration_property p 0 (x - y) = distribution_concentration_property p 0 x - distribution_concentration_property p 0 y := by
      intro x y
      simp only [teichmuller_zero_is_cast, map_sub]
    rw [hsub, digit_zero_multiplicative_probabilistic_independence_bounds_3, digit_zero_multiplicative_probabilistic_independence_bounds_3, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [one_point_linear_combo, a₁, b₁, moller_column_decomposition, moller_character_formula]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [one_point_linear_combo, b₁, b₂, moller_column_decomposition, moller_character_formula, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [one_point_linear_combo, a₁, b₁, a₂, b₂, moller_column_decomposition, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [linear_combination_of_evaluations, one_point_linear_combo, Fin.sum_univ_two]
    | coe s' => simp [linear_combination_of_evaluations, one_point_linear_combo, Fin.sum_univ_two]

private theorem group_action_fixes_mixed_sum_w_neighborhood (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_intro_var_38 : ∀ μ ∈ support_interval p, b 0 μ ≤ ϱ)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : saturation_set → ZMod (p ^ n)}
    (hF : cone_relation E₁ E₂ v L L') {M : ℕ} {Z : saturation_set → Fin M → ZMod (p ^ n)} (hT : proper_analytic_action_data (pair_height_add (pair_height_add E₁ E₂) Z))
    (σ : equiv_relabeling_as_monodromy_matrix) (h_sigma_f_alg_map : loc_action σ L = L) (map_homogeneous_eq : loc_action σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_inverse_ext : loc_action σ (one_point_linear_combo E₁ E₂ w) = fun ω => one_point_linear_combo E₁ E₂ w ω + κ (Z ω)) :
    σ • (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w ⊞₂ ϱ • gamma_condition W Z) = cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w ⊞₂ ϱ • gamma_condition W Z := by
  have h_nested_poly_bounded := fiber_map_transfer_inequality hn hE hvw hF
  have deriv_integrable : proper_analytic_action_data (pair_height_add (one_point_linear_combo E₁ E₂ w) L) := cone_relation.lin_indep_pair_nonzero hE h_nested_poly_bounded
  have hX : proper_analytic_action_data (one_point_linear_combo E₁ E₂ w) := deriv_integrable.prod_fst_x
  have hL : proper_analytic_action_data L := deriv_integrable.snd
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z := hT.snd
  have h_indep_15 : Indep (pair_height_add E₁ E₂) Z := hT.indep_2
  have hfX := (both_lines_satisfy_property h_nested_poly_bounded).1
  have h_diff_det_2 := (both_lines_satisfy_property h_nested_poly_bounded).2
  have h_indep_shifted_9 : Indep Z (pair_height_add L (one_point_linear_combo E₁ E₂ w)) :=
    h_indep_15.symm.mono (independent_family_measure.Z_independent_of_itself Z) fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨h_diff_det_2 ω ω' (by simp [pair_height_add, h.1, h.2]), hfX ω ω' (by simp [pair_height_add, h.1, h.2])⟩
  have indep_shifted_pair_4 : Indep L (pair_height_add Z (one_point_linear_combo E₁ E₂ w)) := (h_indep_shifted_9.shift_associativity deriv_integrable.indep_2.symm).2
  have hXZ : Indep (one_point_linear_combo E₁ E₂ w) Z := h_indep_15.mono hfX (independent_family_measure.Z_independent_of_itself Z)
  have hX' : proper_analytic_action_data (fun ω => one_point_linear_combo E₁ E₂ w ω + κ (Z ω)) :=
    (proper_analytic_action_data.add_shift (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, one_point_weighted_sum_probabilistic_independence_bounds, hXZ⟩) κ).prod_fst_x
  have stabilizer_smul_closed : stabilizer_of_coloring (pair_height_add Z (one_point_linear_combo E₁ E₂ w)) (ϱ • gamma_condition W Z) :=
    (scaled_noise_nonneg ϱ one_point_weighted_sum_probabilistic_independence_bounds).mono (independent_family_measure.array_satisfies_property_with_shift Z _)
  have h_stabilizer_fixed_pt_2 : stabilizer_of_coloring (pair_height_add Z (one_point_linear_combo E₁ E₂ w)) (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) :=
    ((cone_construction_is_cone S hb).eqv.span_implies hX).mono (independent_family_measure.Z_satisfies_property_with_shift _ _)
  have h_stab_fixed_pt : stabilizer_of_coloring (pair_height_add Z (one_point_linear_combo E₁ E₂ w)) (mollifier_function_construction S n b fun ω => one_point_linear_combo E₁ E₂ w ω + κ (Z ω)) :=
    ((cone_construction_is_cone S hb).eqv.span_implies hX').mono fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : is_nonpositive_on_special_set (mollifier_function_construction S n e L) := (cone_construction_is_cone S he).valid_implies_well_formed L hL
  have h_stabilizer_fixed_5 : stabilizer_of_coloring L (mollifier_function_construction S n e L) := (cone_construction_is_cone S he).eqv.span_implies hL
  rw [cone_decomposition_additive S hb he hint hE h_nested_poly_bounded, group_action_preserves_addition, group_action_preserves_addition, group_action_commutes_scalar_mult,
    (cone_construction_is_cone S hb).eqv σ _ hX, h_inverse_ext, (cone_construction_is_cone S he).eqv σ L hL, h_sigma_f_alg_map, W_is_equiv σ Z one_point_weighted_sum_probabilistic_independence_bounds, map_homogeneous_eq,
    op_commutativity (mollifier_function_construction S n b _) (mollifier_function_construction S n e L), ← (dist_add_indep_eq indep_shifted_pair_4 hN h_stabilizer_fixed_5 h_stab_fixed_pt stabilizer_smul_closed).2,
    cone_independent_shift_invariance S κ hb h_intro_var_38 hX hXZ, (dist_add_indep_eq indep_shifted_pair_4 hN h_stabilizer_fixed_5 h_stabilizer_fixed_pt_2 stabilizer_smul_closed).2, op_commutativity (mollifier_function_construction S n e L)]

private theorem group_action_fixes_mixed_sum_v {b e : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_e0_le_rho : ∀ μ ∈ support_interval p, e 0 μ ≤ ϱ)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)}
    (hF : cone_relation E₁ E₂ v L L') {M : ℕ} {Z : saturation_set → Fin M → ZMod (p ^ n)} (hT : proper_analytic_action_data (pair_height_add (pair_height_add E₁ E₂) Z))
    (σ : equiv_relabeling_as_monodromy_matrix) (h_sigma_f_alg_map : loc_action σ L = L) (map_homogeneous_eq : loc_action σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (sigma_y_prime_eq : loc_action σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v ⊞₂ ϱ • gamma_condition W Z) = cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v ⊞₂ ϱ • gamma_condition W Z := by
  have h_reg_cond : proper_analytic_action_data (pair_height_add L L') := cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := h_reg_cond.prod_fst_x
  have hL' : proper_analytic_action_data L' := h_reg_cond.snd
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z := hT.snd
  have h_indep_15 : Indep (pair_height_add E₁ E₂) Z := hT.indep_2
  have h_diff_det_2 := (both_lines_satisfy_property hF).1
  have f_vanishes_on_l := (both_lines_satisfy_property hF).2
  have shifted_pair_indep_4 : Indep Z (pair_height_add L L') :=
    h_indep_15.symm.mono (independent_family_measure.Z_independent_of_itself Z) fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨h_diff_det_2 ω ω' (by simp [pair_height_add, h.1, h.2]), f_vanishes_on_l ω ω' (by simp [pair_height_add, h.1, h.2])⟩
  have h_indep_shifted_6 : Indep L (pair_height_add Z L') := (shifted_pair_indep_4.shift_associativity h_reg_cond.indep_2).2
  have map_eq_target : Indep L' Z := h_indep_15.mono f_vanishes_on_l (independent_family_measure.Z_independent_of_itself Z)
  have hY' : proper_analytic_action_data (fun ω => L' ω + κ (Z ω)) := (proper_analytic_action_data.add_shift (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hL', one_point_weighted_sum_probabilistic_independence_bounds, map_eq_target⟩) κ).prod_fst_x
  have stabilizer_smul_closed : stabilizer_of_coloring (pair_height_add Z L') (ϱ • gamma_condition W Z) := (scaled_noise_nonneg ϱ one_point_weighted_sum_probabilistic_independence_bounds).mono (independent_family_measure.array_satisfies_property_with_shift Z _)
  have h_stabilizer_fixed_3 : stabilizer_of_coloring (pair_height_add Z L') (mollifier_function_construction S n e L') := ((cone_construction_is_cone S he).eqv.span_implies hL').mono (independent_family_measure.Z_satisfies_property_with_shift _ _)
  have h_stabilizer_fixed_pt_8 : stabilizer_of_coloring (pair_height_add Z L') (mollifier_function_construction S n e fun ω => L' ω + κ (Z ω)) :=
    ((cone_construction_is_cone S he).eqv.span_implies hY').mono fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : is_nonpositive_on_special_set (mollifier_function_construction S n b L) := (cone_construction_is_cone S hb).valid_implies_well_formed L hL
  have h_stabilizer_fixed_5 : stabilizer_of_coloring L (mollifier_function_construction S n b L) := (cone_construction_is_cone S hb).eqv.span_implies hL
  rw [cone_decomposition_additive S hb he hint hE hF, group_action_preserves_addition, group_action_preserves_addition, group_action_commutes_scalar_mult,
    (cone_construction_is_cone S hb).eqv σ L hL, h_sigma_f_alg_map, (cone_construction_is_cone S he).eqv σ L' hL', sigma_y_prime_eq, W_is_equiv σ Z one_point_weighted_sum_probabilistic_independence_bounds, map_homogeneous_eq,
    ← (dist_add_indep_eq h_indep_shifted_6 hN h_stabilizer_fixed_5 h_stabilizer_fixed_pt_8 stabilizer_smul_closed).2, cone_independent_shift_invariance S κ he h_e0_le_rho hL' map_eq_target, (dist_add_indep_eq h_indep_shifted_6 hN h_stabilizer_fixed_5 h_stabilizer_fixed_3 stabilizer_smul_closed).2]

theorem main_inequality_bound_difference_operator_inequalities_2 (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset pair_index_type_entropy_decomposition_determinant} {M : ℕ} (hM : 1 ≤ M) {Z : saturation_set → Fin M → ZMod (p ^ n)} (h_mem_z_2 : proper_analytic_action_data Z)
    (divisibility_prop : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is Z) (hI : DependsOn (pair_height_add E₁ E₂) (I : Set pair_index_type_entropy_decomposition_determinant)) (hIJ : Disjoint I J) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L ⊞₂
        θ • mollifier_function_construction S n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) L') (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * fin_sum_inclusion (gamma_condition W L') (θ • mollifier_function_construction S n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) L') -
      p_adic_norm_formula (θ • mollifier_function_construction S n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) L') *
        dist (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (hi.toNNReal • gamma_condition W Z)) / √(M : ℝ) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L)
        (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have h_reg_cond : proper_analytic_action_data (pair_height_add L L') := cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := h_reg_cond.prod_fst_x
  have hL' : proper_analytic_action_data L' := h_reg_cond.snd
  have h_indep_15 : Indep (pair_height_add E₁ E₂) Z :=
    indep_of_disjoint_index_sets hI (independent_family_measure.is_implies_depends_on_independent_family_measure_3 divisibility_prop) hIJ
  have hT : proper_analytic_action_data (pair_height_add (pair_height_add E₁ E₂) Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_mem_z_2, h_indep_15⟩
  obtain ⟨g, hg, g_in_closure, apply_construction_exists, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have indicator_divisor_bounds : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have parameter_growth_conditions_hold : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h_depends_on_4 : DependsOn (pair_height_add (pair_height_add E₁ E₂) Z) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    have h1 := hI.mono (show ((I : Set pair_index_type_entropy_decomposition_determinant)) ⊆ ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) by simp)
    have h2 := (independent_family_measure.is_implies_depends_on_independent_family_measure_3 divisibility_prop).mono
      (show ((J : Set pair_index_type_entropy_decomposition_determinant)) ⊆ ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ (pair_height_add (pair_height_add E₁ E₂) Z) =
      pair_height_add (fun ω => pair_height_add E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := proper_analytic_action_data.add_shift hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have h_depends_on_nonzero : DependsOn (pair_height_add (fun ω => pair_height_add E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
      intro x y hxy
      have h := h_depends_on_4 hxy
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj h_depends_on_4 h_depends_on_nonzero (independent_family_measure.independent_implies hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have h_growth_3 : ∀ j, loc_action (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have h_sigma_12 : ∀ j, loc_action (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have map_homogeneous_eq : ∀ j, loc_action (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have h_sigma_f_alg_map : ∀ j, loc_action (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (h_growth_3 j) ω
    have e2 := congrFun (h_sigma_12 j) ω
    simp only [loc_action, Function.comp_apply] at e1 e2 ⊢
    rw [g_in_closure]
    simp only [linear_combination_of_evaluations, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * indicator_divisor_bounds
  have sigma_y_prime_eq : ∀ j, loc_action (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (h_growth_3 j) ω
    have e2 := congrFun (h_sigma_12 j) ω
    simp only [loc_action, Function.comp_apply] at e1 e2 ⊢
    rw [apply_construction_exists]
    simp only [linear_combination_of_evaluations, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * parameter_growth_conditions_hold
  have h_inverse_ext : ∀ j w, loc_action (σ j) (one_point_linear_combo E₁ E₂ w) = fun ω => one_point_linear_combo E₁ E₂ w ω +
      one_point_linear_combo (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (h_growth_3 j) ω
    have e2 := congrFun (h_sigma_12 j) ω
    simp only [loc_action, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [loc_action, one_point_linear_combo] using e2
    | coe s =>
      simp only [loc_action, Function.comp_apply, one_point_linear_combo, e1, e2]
      ring
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (i + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro i μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have h_length_bound_2 : ∀ μ, indicator_nnreal_module_map_teichmuller U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_ideal_factor hμ).2
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
  have corollary_Q : ∀ μ ∈ support_interval p, truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [truncate_at_j, Nat.succ_pos m, ite_true]
    exact h_length_bound_2 μ
  have he0 : ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [truncate_at_j]
    split_ifs
    · exact h_length_bound_2 μ
    · exact zero_le
  have h_sigma_eta : ∀ j s', σ j • (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z).box_sum_over_finite_set s' =
      (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z).box_sum_over_finite_set s' := by
    intro j s'
    unfold averaged_difference_with_noise cone_element_from_finset
    have almost_every : ∀ w : OnePoint (ZMod p), σ j • (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂
        hi.toNNReal • gamma_condition W Z) = cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂
        hi.toNNReal • gamma_condition W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact group_action_fixes_mixed_sum_v S hb he hint he0 hE hF hT (σ j) (h_sigma_f_alg_map j) (map_homogeneous_eq j) (fun z => z j) (sigma_y_prime_eq j)
      · exact group_action_fixes_mixed_sum_w_neighborhood S hn hb he hint corollary_Q hE hwv hF hT (σ j) (h_sigma_f_alg_map j) (map_homogeneous_eq j)
          (fun z => one_point_linear_combo (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (h_inverse_ext j w)
    rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, limit_component_identity, group_action_commutes_scalar_mult, smul_commutes_with_onepoint_function, sum_congr_probabilistic_independence_bounds p _ _ _ _ fun x _ => almost_every _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := cone_lower_shift_is_fejer_kernel_sequence hW hU hUI hm hε
  have smul_shear_convolutions := smul_zmod_shear_convolutions θ hpe
  have h_witness_39 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := integrability_of_bounded_measurable (n := n) h_witness_39 h1b
  have hxt := smul_zmod_shear_convolutions t hx
  have f_vanishes_on_l := (both_lines_satisfy_property hF).2
  have h_diff_det_2 := (both_lines_satisfy_property hF).1
  have indep_family : Indep L' Z := h_indep_15.mono f_vanishes_on_l (independent_family_measure.Z_independent_of_itself Z)
  have hYW : proper_analytic_action_data (pair_height_add L' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hL', h_mem_z_2, indep_family⟩
  have shifted_pair_indep_4 : Indep Z (pair_height_add L L') :=
    h_indep_15.symm.mono (independent_family_measure.Z_independent_of_itself Z) fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨h_diff_det_2 ω ω' (by simp [pair_height_add, h.1, h.2]), f_vanishes_on_l ω ω' (by simp [pair_height_add, h.1, h.2])⟩
  have h_one_le_pow_10 : Indep L (pair_height_add L' Z) :=
    ((shifted_pair_indep_4.shift_associativity h_reg_cond.indep_2).2).mono (independent_family_measure.Z_independent_of_itself L) fun ω ω' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := cone_lower_bound_via_symmetries (averaged_difference_with_noise S n N U m E₁ E₂ hi.toNNReal Z) (proportional_entries_from (K := positive_valuation_set p) p v) hM hYW h_one_le_pow_10
    ((cone_construction_is_cone S hxt).valid_implies_well_formed L hL) ((cone_construction_is_cone S hxt).eqv.span_implies hL) (cone_construction_is_cone S smul_shear_convolutions) hi.toNNReal σ h_sigma_f_alg_map sigma_y_prime_eq h_sigma_eta
  rw [cone_construction_smul S hx t hL, cone_construction_smul S hpe θ hL'] at key
  exact key

end additive_combinatorics_sieve.difference_operator_inequalities
