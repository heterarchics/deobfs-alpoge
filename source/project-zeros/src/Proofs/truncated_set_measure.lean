module
public import Proofs.cone_shift_invariance_2
import Proofs.cone_sequence_extension

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

namespace cone_truncation_and_extension

theorem min_preserves (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem sieve_construction_is_valid (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1
  refine ⟨(hm i).indicator complex_structure_sq, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem truncated_measure_inequality (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (hE : uniform_random_variable E) :
    norm_from_origin (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E) ≤ norm_from_origin (mollifier_function_construction S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : product_finite_type → ZMod (p ^ 0)), mollifier_function_construction S 0 c L = 0 := by
      intro c L
      simp [mollifier_function_construction, span_of_finset_pairwise]
    unfold probabilistic_independence_bounds.meet_ladder
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.midpoint_zero_left, iterated_step.fixed_point_implies_projection_identity (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g), normed_smul_metric_space.norm_zero_normed_cone_structure_3]
      exact normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
    · rw [normed_smul_metric_space.norm_zero_normed_cone_structure_3]
      exact normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨true_side_finset, h_nonneg_side, h_trans_3⟩ := cone_sequence_extension hE
    have bound_monotone_exponent := sc_butterfly_convolution.zmod_shift_division D t (fun i => sieve_construction_is_valid ha i) (by have := S.prime_bound_2; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (cone_construction_is_cone S ha).eqv (fun L hL => cone_measure_triple_relation S ha hL) h_trans_3
    rw [h_nonneg_side] at bound_monotone_exponent
    have hcap : ((fun _ _ => t) ⊓ fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) = fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, min_comm]
      · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
    have box_extension_bound := (cone_measure_triple_relation S (min_preserves ha t) hE).pushforward_measure.2.1
    have hsq : norm_from_origin (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E) ^ 2 ≤
        norm_from_origin (mollifier_function_construction S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [box_extension_bound]
      have hd := busemann_nonneg (weighted_sum_construction_probabilistic_independence_bounds W (m + 1) E) (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E)
        (digit_weighted_sum D (m + 1) ((fun _ _ => t) ⊓ fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) E)
      rw [hcap] at bound_monotone_exponent hd
      nlinarith [sq_nonneg (shifted_distance_infimum (weighted_sum_construction_probabilistic_independence_bounds W (m + 1) E) (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E)
        (digit_weighted_sum D (m + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min (a i μ) t) E))]
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S (m + 1) a) E),
      normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (mollifier_function_construction S (m + 1) (fun i μ => min (a i μ) t) E)]

end cone_truncation_and_extension

theorem truncated_set_equality (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (hE : uniform_random_variable E) :
    probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E = mollifier_function_construction S n (fun i μ => min (a i μ) t) E := by
  have hC := cone_truncation_and_extension.truncated_measure_inequality S ha t hE
  have hb : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) t := cone_truncation_and_extension.min_preserves ha t
  obtain ⟨E', proper_analytic_data_20, hind⟩ := probabilistic_independence_bounds.exists_independent_rename (ZMod (p ^ n)) hE.1
  have h_mem_span_3 : uniform_random_variable (shifted_pair E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, proper_analytic_data_20, hind.symm⟩
  set q := mollifier_function_construction S n fun i μ => min (a i μ) t with hq
  set S' : product_finite_type → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := mollifier_function_construction S n a E' ⊞₂ t • kernel_quotient_path_construction W S' with hu
  have hm : probabilistic_independence_bounds.meet_ladder W t (mollifier_function_construction S n a) E = preserves_truncation E u := equiv_map_expansion (W := W) (cone_construction_is_cone S ha).eqv t h_mem_span_3
  rw [hm] at hC ⊢
  have h_rat_between : eqv_and_measurable_structure q := cone_construction_is_cone S hb
  have hbt : ∀ μ ∈ open_interval_one_to_p p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have lie_basis_def : Le q fun E => t • kernel_quotient_path_construction W E := cone_bounded_by_scalar_cone_evaluation_decomposition_3 S hb hbt
  have h_loc_condition_2 : Loc S' := by
    obtain ⟨I, hI⟩ := h_mem_span_3.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have bilinear_form_action_on_f_i : measurable_wrt S' (shifted_pair E E') := independent_family_measure.loc_composed_measurable (shifted_pair E E') fun z => z.1 + z.2
  have h_stabilizer_38 : stabilizer_of_coloring (shifted_pair E E') (mollifier_function_construction S n a E') := ((cone_construction_is_cone S ha).eqv.span_implies proper_analytic_data_20).mono (independent_family_measure.indep_right E E')
  have stabilizer_smul_closed : stabilizer_of_coloring (shifted_pair E E') (t • kernel_quotient_path_construction W S') := iterated_step.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (W := W) h_loc_condition_2).mono bilinear_form_action_on_f_i) t
  have h_stabilizer_fixed_pt_20 : stabilizer_of_coloring (shifted_pair E E') u := iterated_step.indep_add_mem h_stabilizer_38 stabilizer_smul_closed
  have L1 : approx_shift_invariance 0 q (shifted_pair E E') (fun z => z.1 + z.2) (t • kernel_quotient_path_construction W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (independent_family_measure.indep_self B) bilinear_form_action_on_f_i
    exact (dist_eq_zero.2 (cone_independent_shift_invariance S (fun z => z) hb hbt hB hiS)).le
  have h_approx_bound_2 : approx_shift_invariance 0 q (shifted_pair E E') (fun z => z.1 + z.2) u := by
    have h := approx_shift_invariance.box h_rat_between stabilizer_smul_closed h_stabilizer_38 L1
    rwa [normed_smul_metric_space.op_commutativity (t • kernel_quotient_path_construction W S')] at h
  have L2 : approx_shift_invariance 0 q (shifted_pair E E') (fun z => -z.2) (mollifier_function_construction S n a E') := by
    intro B hB hi
    have h_equiv_non_top : uniform_random_variable (shifted_pair B E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB, proper_analytic_data_20, hi.mono (independent_family_measure.indep_self B) (independent_family_measure.indep_right E E')⟩
    have h_polarization : uniform_random_variable (shifted_pair B fun ω => -E' ω) := uniform_random_variable.indep_respects_indistinguishability h_equiv_non_top (by
      intro ω ω'
      simp [shifted_pair, Prod.mk.injEq, neg_inj])
    have h1 := cone_monotonicity_cone_evaluation_decomposition S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) h_polarization
    rw [cone_negation_invariance S ha proper_analytic_data_20] at h1
    exact (dist_eq_zero.2 h1).le
  have encoding_degree_bound_transfer : approx_shift_invariance 0 q (shifted_pair E E') (fun z => -z.2) u := approx_shift_invariance.box h_rat_between h_stabilizer_38 stabilizer_smul_closed L2
  have hshift : approx_shift_invariance 0 q (shifted_pair E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.rel_update hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : product_finite_type → ZMod (p ^ n) := fun ω => B ω + -E' ω with h_b_eq
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (h_approx_bound_2 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (encoding_degree_bound_transfer B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [h_b_eq]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : norm_from_origin (q E) ^ 2 - 0 * norm_from_origin (q E) ≤ inner_product_form (q E) u :=
    quadratic_bound_via_local_section (f := Prod.fst) h_rat_between lie_basis_def h_mem_span_3.1 hE h_stabilizer_fixed_pt_20 hshift
  have h_stabilizer_35 : q E ∈ {y : W.M.F | stabilizer_of_coloring E y} := h_rat_between.eqv.span_implies hE
  have hB : inner_product_form u (q E) ≤ inner_product_form (preserves_truncation E u) (q E) :=
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed E).1 (fixed_set_of_cocycle_nonempty_closed E).2 u).2.2.1 (q E) h_stabilizer_35
  have hd := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (preserves_truncation E u) (q E)
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure (q E) u] at hA
  have hsq : dist (preserves_truncation E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (preserves_truncation E u), normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := preserves_truncation E u) (y := q E)])

end additive_combinatorics_sieve.Cone
