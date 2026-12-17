module
public import Proofs.cone_shift_invariance_2
import Proofs.cone_sequence_extension

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

namespace cone_truncation_and_extension

theorem min_preserves_predicate (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem sieve_construction_is_valid (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have complex_structure_sq : MeasurableSet (support_interval p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1
  refine ⟨(hm i).indicator complex_structure_sq, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem truncated_measure_inequality (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (hE : proper_analytic_action_data E) :
    p_adic_norm_formula (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E) ≤ p_adic_norm_formula (mollifier_function_construction S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : saturation_set → ZMod (p ^ 0)), mollifier_function_construction S 0 c L = 0 := by
      intro c L
      simp [mollifier_function_construction, span_of_finset_pairwise]
    unfold probabilistic_independence_bounds.meet_ladder
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.midpoint_zero_left, weight_data_structure_analytic_structural_axioms.fixed_point_implies_projection_identity (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g), normed_smul_metric_space.norm_zero_normed_cone_structure_3]
      exact normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
    · rw [normed_smul_metric_space.norm_zero_normed_cone_structure_3]
      exact normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨true_side_finset, h_nonneg_side, h_trans_2⟩ := cone_sequence_extension hE
    have bound_monotone_exponent := sc_butterfly_convolution.approximation_bound_with_error D t (fun i => sieve_construction_is_valid ha i) (by have := S.prime_bound_3; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (cone_construction_is_cone S ha).eqv (fun L hL => cone_measure_triple_relation S ha hL) h_trans_2
    rw [h_nonneg_side] at bound_monotone_exponent
    have hcap : ((fun _ _ => t) ⊓ fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) = fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ support_interval p
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, min_comm]
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
    have box_extension_bound := (cone_measure_triple_relation S (min_preserves_predicate ha t) hE).measure_m_equals_opaque_constant.2.1
    have hsq : p_adic_norm_formula (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E) ^ 2 ≤
        p_adic_norm_formula (mollifier_function_construction S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [box_extension_bound]
      have hd := busemann_nonneg (weighted_sum_construction_probabilistic_independence_bounds W (m + 1) E) (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E)
        (digit_weighted_sum D (m + 1) ((fun _ _ => t) ⊓ fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) E)
      rw [hcap] at bound_monotone_exponent hd
      nlinarith [sq_nonneg (shifted_distance_infimum (weighted_sum_construction_probabilistic_independence_bounds W (m + 1) E) (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E)
        (digit_weighted_sum D (m + 1) (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min (a i μ) t) E))]
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E),
      normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (mollifier_function_construction S (m + 1) (fun i μ => min (a i μ) t) E)]

end cone_truncation_and_extension

theorem truncated_set_equality (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (hE : proper_analytic_action_data E) :
    probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E = mollifier_function_construction S n (fun i μ => min (a i μ) t) E := by
  have hC := cone_truncation_and_extension.truncated_measure_inequality S ha t hE
  have hb : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) t := cone_truncation_and_extension.min_preserves_predicate ha t
  obtain ⟨E', proper_analytic_data_6, hind⟩ := probabilistic_independence_bounds.integer_module_rank_bound (ZMod (p ^ n)) hE.1
  have h_mem_span_2 : proper_analytic_action_data (pair_height_add E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, proper_analytic_data_6, hind.symm⟩
  set q := mollifier_function_construction S n fun i μ => min (a i μ) t with hq
  set S' : saturation_set → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := mollifier_function_construction S n a E' ⊞₂ t • gamma_condition W S' with hu
  have hm : probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E = preserves_truncation E u := equiv_map_expansion (W := W) (cone_construction_is_cone S ha).eqv t h_mem_span_2
  rw [hm] at hC ⊢
  have h_rat_between : eqv_and_measurable_structure q := cone_construction_is_cone S hb
  have hbt : ∀ μ ∈ support_interval p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have lie_basis_def : Le q fun E => t • gamma_condition W E := cone_bounded_by_scalar_cone_evaluation_decomposition_3 S hb hbt
  have h_loc_condition : Loc S' := by
    obtain ⟨I, hI⟩ := h_mem_span_2.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [pair_height_add, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have bilinear_form_action_on_f_i : measurable_wrt S' (pair_height_add E E') := independent_family_measure.measurable_function_is_renaming (pair_height_add E E') fun z => z.1 + z.2
  have h_stabilizer_16 : stabilizer_of_coloring (pair_height_add E E') (mollifier_function_construction S n a E') := ((cone_construction_is_cone S ha).eqv.span_implies proper_analytic_data_6).mono (independent_family_measure.Z_satisfies_property_with_shift E E')
  have stabilizer_smul_closed : stabilizer_of_coloring (pair_height_add E E') (t • gamma_condition W S') := weight_data_structure_analytic_structural_axioms.measurable_smul_closed ((W_Z_satisfies_predicate (W := W) h_loc_condition).mono bilinear_form_action_on_f_i) t
  have h_stabilizer_fixed_pt_12 : stabilizer_of_coloring (pair_height_add E E') u := weight_data_structure_analytic_structural_axioms.predicate_closed_under_addition_sieve_projection_bounds h_stabilizer_16 stabilizer_smul_closed
  have L1 : approx_shift_invariance 0 q (pair_height_add E E') (fun z => z.1 + z.2) (t • gamma_condition W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (independent_family_measure.Z_independent_of_itself B) bilinear_form_action_on_f_i
    exact (dist_eq_zero.2 (cone_independent_shift_invariance S (fun z => z) hb hbt hB hiS)).le
  have h_approx_bound : approx_shift_invariance 0 q (pair_height_add E E') (fun z => z.1 + z.2) u := by
    have h := approx_shift_invariance.box h_rat_between stabilizer_smul_closed h_stabilizer_16 L1
    rwa [normed_smul_metric_space.op_commutativity (t • gamma_condition W S')] at h
  have L2 : approx_shift_invariance 0 q (pair_height_add E E') (fun z => -z.2) (mollifier_function_construction S n a E') := by
    intro B hB hi
    have h_equiv_non_top : proper_analytic_action_data (pair_height_add B E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB, proper_analytic_data_6, hi.mono (independent_family_measure.Z_independent_of_itself B) (independent_family_measure.Z_satisfies_property_with_shift E E')⟩
    have h_polarization : proper_analytic_action_data (pair_height_add B fun ω => -E' ω) := proper_analytic_action_data.indep_respects_indistinguishability h_equiv_non_top (by
      intro ω ω'
      simp [pair_height_add, Prod.mk.injEq, neg_inj])
    have h1 := cone_monotonicity_cone_evaluation_decomposition S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) h_polarization
    rw [cone_negation_invariance S ha proper_analytic_data_6] at h1
    exact (dist_eq_zero.2 h1).le
  have encoding_degree_bound_transfer : approx_shift_invariance 0 q (pair_height_add E E') (fun z => -z.2) u := approx_shift_invariance.box h_rat_between h_stabilizer_16 stabilizer_smul_closed L2
  have hshift : approx_shift_invariance 0 q (pair_height_add E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.apply_equiv_x hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : saturation_set → ZMod (p ^ n) := fun ω => B ω + -E' ω with h_b_eq
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (h_approx_bound B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (encoding_degree_bound_transfer B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [h_b_eq]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : p_adic_norm_formula (q E) ^ 2 - 0 * p_adic_norm_formula (q E) ≤ fin_sum_inclusion (q E) u :=
    quadratic_bound_via_local_section (f := Prod.fst) h_rat_between lie_basis_def h_mem_span_2.1 hE h_stabilizer_fixed_pt_12 hshift
  have h_stabilizer_14 : q E ∈ {y : W.M.F | stabilizer_of_coloring E y} := h_rat_between.eqv.span_implies hE
  have hB : fin_sum_inclusion u (q E) ≤ fin_sum_inclusion (preserves_truncation E u) (q E) :=
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed E).1 (fixed_set_of_cocycle_nonempty_closed E).2 u).2.2.1 (q E) h_stabilizer_14
  have hd := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (preserves_truncation E u) (q E)
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric (q E) u] at hA
  have hsq : dist (preserves_truncation E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (preserves_truncation E u), normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := preserves_truncation E u) (y := q E)])

end additive_combinatorics_sieve.Cone
