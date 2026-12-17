module

public import Proofs.subgaussian_eval_bound
public import Proofs.convolution_measurable_entropy
import Proofs.approximation_independence

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (predicate_implies_measure_equality)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence (cone_mem_cone)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (apply_equiv_x)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico (add)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Le
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Le (trans)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Le
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (all_steps_in_complement_family indep_box_projection_eq dist_add_indep_eq pythagorean_indep_families inner_indep_families_zero witt_congruence_pair)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (subgaussian_moment_bound lift_of_lift_eq_self reduction_injective_probabilistic_independence_bounds digit_trunc_bijective swap_sum_components fixed_set_of_cocycle_nonempty_closed)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (distribution_concentration_property digit_shift digit_of_reduction digit_zero_additive_probabilistic_independence_bounds_3 digit_zero_multiplicative_probabilistic_independence_bounds_3 W_is_equiv)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (smul_finite_sum divide_to_zmod_p_pow_j trunc_additive_cocycle trunc_up_complement trunc_mul_cocycle nonneg_pairing_probabilistic_independence_bounds_3)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (isUnit_iff_coeff_zero_ne reduction_preserves_units relation_preserved_under_shift_probabilistic_independence_bounds busemann_parallel_dist_comparison busemann_parallel_from_shifted_eq quadratic_bound_via_local_section)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (truncated_composition_in_kernel reduction_additive residue_map_multiplicative_valuation_subring_residue_4 reduction_transitive_probabilistic_independence_bounds reduction_at_n_is_identity up_eq_mul_p)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (identity_lift_in_equivalence_class)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair (valid_implies_well_formed)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.witt_congruence_pair
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

abbrev divisibility_structure (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : Type := (saturation_set → ZMod (p ^ j)) → W.M.F
def weighted_sum_construction_probabilistic_independence_bounds (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : divisibility_structure W j := fun E => span_of_finset_pairwise (Finset.range j) fun i => gamma_condition W (truncated_composition_in_kernel p i ∘
    E)
def box_sum_with_base (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) (B : partition_block) : divisibility_structure W j := fun E =>
  span_of_finset_pairwise (Finset.range j) fun i => gamma_condition W (fun ω => (E ω).val / p ^ i) ⊞₂ B.neg_2 W
def digit_weighted_sum (D : dense_data_structure W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : divisibility_structure W j := fun E =>
  span_of_finset_pairwise (Finset.range j) fun i => D.convolution_decomposition_under_partition (γ i) (distribution_concentration_property p i ∘ E)
abbrev divisibility_structure.up {j : ℕ} (n : ℕ) (x : divisibility_structure W j) : divisibility_structure W n := fun E => x (truncated_composition_in_kernel p j ∘ E)
def lift_one_plus {j : ℕ} (G : divisibility_structure W j) : divisibility_structure W (j + 1) := fun L => gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ G (divide_to_zmod_p_pow_j p j ∘ L)
variable (D : dense_data_structure W) (η l : ℝ)
def constant_gamma_eta (j : ℕ) : divisibility_structure W j := digit_weighted_sum D j fun _ => interval_indicator_probabilistic_independence_bounds_3 η l
def local_chart_structure_nonvanishing_interpolation (j : ℕ) : divisibility_structure W j := digit_weighted_sum D j fun _ => 1 - interval_indicator_probabilistic_independence_bounds_3 η l
def has_relatively_compact_range (j : ℕ) : divisibility_structure W (j + 1) := fun L => local_chart_structure_nonvanishing_interpolation D η l j (divide_to_zmod_p_pow_j p j ∘ L)
def piecewise_weight_coefficient (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • interval_indicator_probabilistic_independence_bounds_3 η l else 0) + (if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0) + if i = j then γ
      * interval_indicator_probabilistic_independence_bounds_3 η l else 0
def digit_weighted_with_piecewise_gamma (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : divisibility_structure W (j + 1) := digit_weighted_sum D (j + 1) (piecewise_weight_coefficient η l j ϱ γ)

structure good_function_structure_probabilistic_independence_bounds (j : ℕ) (G : divisibility_structure W j) : Prop where
  Z_is_equivalence : eqv_and_measurable_structure G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, proper_analytic_action_data E → G (fun ω => β * E ω) = G E
  flat : Le G G
  Z_satisfies_relation : ∀ E, proper_analytic_action_data E → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W j E) (G E) (constant_gamma_eta D η l j E)
  mass : ∀ E, proper_analytic_action_data E → fin_sum_inclusion (gamma_condition W E) (G E) = j * log_ratio_expr η
  up_le_lift_one_plus : Le (G.up (j + 1)) (lift_one_plus G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open convex_finset_sum_and_digit_independence
private theorem range_subset_of_lt {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem eval_is_nonneg {j i : ℕ} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico p γ) : stabilizer_of_coloring (distribution_concentration_property p i ∘ E) (D.convolution_decomposition_under_partition γ (distribution_concentration_property p i ∘ E)) :=
  (D.eqv γ hγ).span_implies (digit_preserves_equidistribution hE hi)
private theorem weighted_sum_satisfies_probabilistic_independence_bounds {j : ℕ} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : stabilizer_of_coloring E (weighted_sum_construction_probabilistic_independence_bounds W j E) :=
  (fixed_set_of_cocycle_nonempty_closed E).1.span_of_finset_pairwise fun i _ ↦ (W_Z_satisfies_predicate (hE.1.comp _)).mono fun _ _ e ↦ congrArg (truncated_composition_in_kernel p i) e
theorem main_decomposition_properties {j : ℕ} {B : partition_block} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hB : B.Is E) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (weighted_sum_construction_probabilistic_independence_bounds W j E) (box_sum_with_base W j B E) ∧ (is_nonpositive_on_special_set (weighted_sum_construction_probabilistic_independence_bounds W j E) ∧ stabilizer_of_coloring E (weighted_sum_construction_probabilistic_independence_bounds W j E)) ∧
      (is_nonpositive_on_special_set (box_sum_with_base W j B E) ∧ B.is_pull_family (box_sum_with_base W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_on_Ico p (γ i)) → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W j E) (box_sum_with_base W j B E) (digit_weighted_sum D j
          γ E)) ∧
      ∀ y, B.bounded_prime_predicate W y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W j E) (box_sum_with_base W j B E) y := by
  have to_onnf_abbrev := fun i (hi : i ∈ Finset.range j) ↦ split_distribution_properties (W := W) hE hB (range_subset_of_lt hi)
    (prefix_sum_eq_partial_sum (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.neg_2 W) (scaled_value_eq_tail_sum (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ midpoint_set_nonempty (to_onnf_abbrev i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ partial_sum_in_convex_hull hE (pc i hi)
    (fun k hk ↦ (to_onnf_abbrev i hi).2.2.2.1 k hk _ (W_Z_satisfies_predicate (hE.1.comp (distribution_concentration_property p k)))) hs
  obtain ⟨o, w_field_2, norm_continuous_comp, bp⟩ := finsum_pairwise_zero (Finset.range j) (fun i hi ↦ (to_onnf_abbrev i hi).1)
    (fun i hi l hl ↦ ⟨by rw [prefix_sum_eq_partial_sum (Finset.mem_range.1 hl).le]; exact pm i hi _ (range_subset_of_lt hl),
      (pc i hi).box _
        (by rw [scaled_value_eq_tail_sum (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (to_onnf_abbrev i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (to_onnf_abbrev i hi).2.1) fun i hi ↦ (to_onnf_abbrev i hi).2.2.1
  refine ⟨o, ⟨w_field_2, weighted_sum_satisfies_probabilistic_independence_bounds hE⟩, ⟨norm_continuous_comp, (bounded_fixed_set_nonempty_closed B).1.span_of_finset_pairwise fun i _ ↦ (bounded_fixed_set_nonempty_closed B).1.box _
    (((W_Z_satisfies_predicate (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.top_tree_pullback_submodule.2⟩, fun γ hγ ↦ (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence o _).2 (bp _ fun i hi ↦ (pc i hi).span_of_finset_pairwise
          fun k hk ↦
    (to_onnf_abbrev i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (eval_is_nonneg hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence o _).2 (bp _ fun i hi ↦ (to_onnf_abbrev i hi).2.2.2.2.2 y hy)⟩
theorem weighted_sum_is_equidistributed (j : ℕ) : Eqv (weighted_sum_construction_probabilistic_independence_bounds W j) := by
  intro g E hE
  simp only [weighted_sum_construction_probabilistic_independence_bounds, smul_finite_sum]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i _ ↦ W_equivariance g (hE.1.comp _)
private theorem digit_projections_independent {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    proper_analytic_action_data (distribution_concentration_property p 0 ∘ L) ∧ proper_analytic_action_data (divide_to_zmod_p_pow_j p j ∘ L) ∧ Indep (distribution_concentration_property p 0 ∘ L) (divide_to_zmod_p_pow_j p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 (bijective_map_preserves_independent hL (digit_trunc_bijective j))
omit [W.IsDense] in
private theorem digit_extraction_compatibility {i j : ℕ} (hi : i ≤ j) (L : saturation_set → ZMod (p ^ (j + 1))) :
    gamma_condition W (truncated_composition_in_kernel p i ∘ divide_to_zmod_p_pow_j p j ∘ L) = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.Ico 1 (i + 1)) L) := by
  refine W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun ω ω' h ↦ (truncation_iff_low_digits_agree hi).2 fun l hl ↦ by
    simpa [digit_shift] using h (l + 1) (by simp; omega)) (approximation_digit_family_iff.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [digit_shift] using (truncation_iff_low_digits_agree hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem digit_split_decomposition {i j : ℕ} (hi : i ≤ j) {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    gamma_condition W (truncated_composition_in_kernel p (i + 1) ∘ L) = gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ gamma_condition W (truncated_composition_in_kernel p i ∘ divide_to_zmod_p_pow_j p j ∘ L) := by
  rw [digit_extraction_compatibility hi, prefix_sum_eq_partial_sum (by omega : i + 1 ≤ j + 1), ← insert_digit_sum_decomposition (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem full_split_at_top_level {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    gamma_condition W L = gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ gamma_condition W (divide_to_zmod_p_pow_j p j ∘ L) := by
  simpa [reduction_at_n_is_identity, Function.comp_def] using digit_split_decomposition le_rfl hL
theorem weighted_sum_recurrence {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L = (j : ℝ≥0) • gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W j (divide_to_zmod_p_pow_j p j ∘ L) ∧
    weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L = weighted_sum_construction_probabilistic_independence_bounds W j (truncated_composition_in_kernel p j ∘ L) ⊞₂ gamma_condition W (truncated_composition_in_kernel p j ∘ L) := by
  obtain ⟨𝒦, cone_indep_bounds, hd⟩ := exists_convex_set_containing_digits (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ partial_sum_in_convex_hull hL (cone_mem_cone cone_indep_bounds) hd hs
  have hr : ∀ i ≤ j + 1, gamma_condition W (truncated_composition_in_kernel p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [prefix_sum_eq_partial_sum hi]; exact m _ fun x ↦ by simp; omega
  unfold weighted_sum_construction_probabilistic_independence_bounds
  refine ⟨?_, ?_⟩
  · rw [finsum_range_succ_zero cone_indep_bounds fun i hi ↦ hr i hi.le, prefix_sum_eq_partial_sum (Nat.zero_le _), Finset.range_zero,
      empty_partial_sum_zero, midpoint_zero_left, finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ digit_split_decomposition (Finset.mem_range.1 hi).le hL,
      finset_sum_distributes_over_binary_op cone_indep_bounds (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [digit_extraction_compatibility (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      finsum_const cone_indep_bounds (hd 0 (by omega)), Finset.card_range]
  · rw [finsum_range_succ cone_indep_bounds fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ congrArg (gamma_condition W)
      (funext fun ω ↦ (reduction_transitive_probabilistic_independence_bounds (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem compact_cover_of_digit_truncations (D : dense_data_structure W) {j : ℕ} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ γ, measurable_bdd_above_on_Ico p γ → ∀ i < j, D.convolution_decomposition_under_partition γ (distribution_concentration_property p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, is_nonpositive_on_special_set x := by
  obtain ⟨𝒦, cone_indep_bounds, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ distribution_concentration_property p i ∘ E) (multivariate_to_univariate hE)
  exact ⟨𝒦, cone_indep_bounds, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem weight_family_is_admissible {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_on_Ico p (γ i)) : eqv_and_measurable_structure (digit_weighted_sum D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [digit_weighted_sum, smul_finite_sum]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ D.eqv _ (h i) g _ (digit_preserves_equidistribution hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, cone_indep_bounds, hb, hN⟩ := compact_cover_of_digit_truncations D hE
    exact hN _ ((convex_finset_sum_and_digit_independence.cone_mem_cone cone_indep_bounds).span_of_finset_pairwise fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem weight_family_linearity {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (h' : ∀ i, measurable_bdd_above_on_Ico p (γ'
    i)) (c : ℝ≥0)
    {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : digit_weighted_sum D j (γ + γ') E = digit_weighted_sum D j γ E ⊞₂ digit_weighted_sum D j γ'
        E ∧
      digit_weighted_sum D j (c • γ) E = c • digit_weighted_sum D j γ E ∧
      fin_sum_inclusion (digit_weighted_sum D j γ E) (digit_weighted_sum D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
                         ∂D.m := by
  obtain ⟨𝒦, cone_indep_bounds, hb, -⟩ := compact_cover_of_digit_truncations D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ digit_preserves_equidistribution hE (Finset.mem_range.1 hi)
  unfold digit_weighted_sum
  refine ⟨(finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (finset_sum_distributes_over_binary_op cone_indep_bounds (m h) (m h')),
    (finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ D.smul (h i) (u i hi) c).trans (scalar_mul_diameter _ _ _).symm, ?_⟩
  rw [pairing_with_sum cone_indep_bounds ((cone_mem_cone cone_indep_bounds).span_of_finset_pairwise (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hermitian_trace_form_symmetric, pairing_with_sum cone_indep_bounds (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    inner_indep_families_zero (digits_independent hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.Z_is_equivalence (h' k)).valid_implies_well_formed _ (u k hk)) (eval_is_nonneg hE (Finset.mem_range.1 hk) (h' k))
      (eval_is_nonneg hE (Finset.mem_range.1 hi) (h i))) (absurd hk), hermitian_trace_form_symmetric]
  exact D.invariant_2 (h k) (h' k) (u k hk)
theorem unit_weight_recovers_W {j : ℕ} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : digit_weighted_sum D j (fun _ => 1) E = gamma_condition W
    E := by
  obtain ⟨𝒦, cone_indep_bounds, hb, -⟩ := compact_cover_of_digit_truncations D hE
  have hd : ∀ i < j, gamma_condition W (distribution_concentration_property p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (digit_preserves_equidistribution hE hi) ▸ hb 1
      (measurable_bdd_above_on_Ico.const 1) i hi
  rw [full_range_partial_sum_eq_E, partial_sum_eq_sum_of_distributions hE cone_indep_bounds hd subset_rfl]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ D.one _ (digit_preserves_equidistribution hE (Finset.mem_range.1 hi))
theorem distribution_up_truncation {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) {E : saturation_set → ZMod
    (p ^ n)}
    (hE : proper_analytic_action_data E) : (digit_weighted_sum D j γ).up n E = digit_weighted_sum D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, cone_indep_bounds, hb, -⟩ := compact_cover_of_digit_truncations D hE
  unfold divisibility_structure.up digit_weighted_sum
  rw [finsum_range_truncate cone_indep_bounds h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi opaque_X_property_from_group_data ↦ by
      simp [not_lt.2 hi, D.integrable_zero_2 (digit_preserves_equidistribution hE opaque_X_property_from_group_data)]]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, digit_of_reduction (Finset.mem_range.1 hi) h]
private theorem distribution_succ_recursive {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) {L : saturation_set → ZMod (p
    ^ (j + 1))}
    (hL : proper_analytic_action_data L) : digit_weighted_sum D (j + 1) γ L =
      D.convolution_decomposition_under_partition (γ 0) (distribution_concentration_property p 0 ∘ L) ⊞₂ digit_weighted_sum D j (fun i => γ (i + 1)) (divide_to_zmod_p_pow_j p j ∘ L) := by
  obtain ⟨𝒦, cone_indep_bounds, hb, -⟩ := compact_cover_of_digit_truncations D hL
  refine (finsum_range_succ_zero cone_indep_bounds fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine finite_sum_congruence_scaled_grid_lattice_3 fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (digit_shift i j (L ω)).symm
theorem equivalence_preserved_under_extension {j n : ℕ} (h : j ≤ n) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) {x x' : W.M.F}
    (hx : stabilizer_of_coloring (truncated_composition_in_kernel p j ∘ E) x) (hx' : stabilizer_of_coloring (truncated_composition_in_kernel p j ∘ E) x') (hn : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W j (truncated_composition_in_kernel p j ∘ E)) x x')
        :
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W m (truncated_composition_in_kernel p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := exists_basis_x (hE.comp (reduction_injective_probabilistic_independence_bounds hm))
      have theta_specialization : measurable_wrt (truncated_composition_in_kernel p j ∘ E) (truncated_composition_in_kernel p m ∘ E) := fun ω ω' e ↦ by
        simpa [reduction_transitive_probabilistic_independence_bounds hjm hm] using congrArg (truncated_composition_in_kernel p j) e
      have unit_shift_lemma := partition_block.predicate_implies_measure_equality ((weighted_sum_satisfies_probabilistic_independence_bounds (W := W) (hE.comp (reduction_injective_probabilistic_independence_bounds hm))).on hB'.ge)
      rw [(weighted_sum_recurrence (hE.comp (reduction_injective_probabilistic_independence_bounds hmn))).2, show truncated_composition_in_kernel p m ∘ truncated_composition_in_kernel p (m + 1) ∘ E = truncated_composition_in_kernel
          p m ∘ E from
        funext fun ω ↦ reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact relation_preserved_under_shift_probabilistic_independence_bounds (ih hm) B'.weight_inverse_exists B'.weight_inverse_exists (partition_block.predicate_implies_measure_equality ((hx.mono theta_specialization).on hB'.ge)) unit_shift_lemma
        (partition_block.predicate_implies_measure_equality ((hx'.mono theta_specialization).on hB'.ge)) unit_shift_lemma
  simpa [Function.comp_def, reduction_at_n_is_identity] using key n h le_rfl
theorem witt_congruence_pair.distribution_concentration_property {j : ℕ} {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) {x : W.M.F} (h : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W j E) x (digit_weighted_sum D j γ E)) :
    (∀ t : ℝ≥0, is_nonpositive_on_special_set (x ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W j E)) ∧ subgaussian_moment_bound x := by
  obtain ⟨B, hB⟩ := exists_basis_x hE
  obtain ⟨ho, ⟨w_field_2, var_in_poly_filtration⟩, -, hk, hoff⟩ := main_decomposition_properties (D := D) hE hB
  obtain ⟨𝒦, cone_indep_bounds, hb, -⟩ := compact_cover_of_digit_truncations D hE
  refine ⟨witt_congruence_pair.valid_implies_well_formed ho (hk γ hγ) h ((weight_family_is_admissible hγ).valid_implies_well_formed E hE)
    fun q hq ↦ ⟨hoff q ?_, w_field_2.inner_normed_atom_zero (var_in_poly_filtration.field_ext_property_implies hE.1) hq⟩, ?_⟩
  · show all_steps_in_complement_family W B.I (B.g⁻¹ • q)
    rw [hq]; exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : subgaussian_moment_bound (digit_weighted_sum D j γ E) :=
    (show digit_weighted_sum D j γ E = _ from finsum_range_eq_univ_fin cone_indep_bounds fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.lift_pair_integrality hp (multivariate_to_univariate hE) (γ ·) fun i ↦ hγ i
  unfold subgaussian_moment_bound at hy ⊢
  rwa [h.measure_m_equals_opaque_constant.1, h.measure_m_equals_opaque_constant.2.1]
private theorem indicator_binary_valued (η l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := by
  unfold interval_indicator_probabilistic_independence_bounds_3
  by_cases h : μ ∈ holds_for_small_eta η l <;> simp [h]
private theorem complement_satisfies_condition (η l : ℝ) : measurable_bdd_above_on_Ico p (1 - interval_indicator_probabilistic_independence_bounds_3 η l) :=
  (measurable_bdd_above_on_Ico.const 1).sub_2 (indicator_measure_property (p := p) η l).1
theorem weighted_function_satisfies_condition {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_on_Ico p γ) (i : ℕ) : measurable_bdd_above_on_Ico p (piecewise_weight_coefficient η l j ϱ
    γ i) := by
  unfold piecewise_weight_coefficient
  refine measurable_bdd_above_on_Ico.add (measurable_bdd_above_on_Ico.add ?_ ?_) ?_ <;> split_ifs
  exacts [(indicator_measure_property η l).smul ϱ, measurable_bdd_above_on_Ico.const 0, hγ.mul (complement_satisfies_condition η l), measurable_bdd_above_on_Ico.const 0,
    hγ.mul (indicator_measure_property η l), measurable_bdd_above_on_Ico.const 0]
private theorem integrability_of_gamma (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.measure_properties_quadratic_form_energy_orthogonality_3
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem product_gamma_integrable (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrability_of_gamma D (hγ.mul hγ')
private theorem sum_weighted_product_formula (j : ℕ) (ϱ bound_3 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (piecewise_weight_coefficient η l j ϱ γ i μ * piecewise_weight_coefficient η l j bound_3 γ' i μ : ℝ) =
      ϱ * bound_3 * (j * interval_indicator_probabilistic_independence_bounds_3 η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (piecewise_weight_coefficient η l j ϱ γ i μ * piecewise_weight_coefficient η l j bound_3 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * bound_3 * interval_indicator_probabilistic_independence_bounds_3 η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * interval_indicator_probabilistic_independence_bounds_3 η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [piecewise_weight_coefficient, Pi.add_apply]
    rcases indicator_binary_valued η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem valid_params_probabilistic_independence_bounds.scaled_cardinality (h : valid_params_probabilistic_independence_bounds p η l) : 3 ≤ p := by
  have := h.prime_bound_3
  omega
theorem bilinear_form_formula_probabilistic_independence_bounds_3 (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {ϱ bound_3 : ℝ≥0} {γ γ'} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
    {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) : fin_sum_inclusion (digit_weighted_with_piecewise_gamma D η l j ϱ γ L) (digit_weighted_with_piecewise_gamma D η l j bound_3 γ' L) =
      ϱ * bound_3 * (j * log_ratio_expr η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_measure_on_Ico p := by
  have hA := integrability_of_gamma D (indicator_measure_property η l)
  unfold digit_weighted_with_piecewise_gamma
  rw [(weight_family_linearity (weighted_function_satisfies_condition hγ) (weighted_function_satisfies_condition (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ product_gamma_integrable D (weighted_function_satisfies_condition hγ i) (weighted_function_satisfies_condition hγ' i)]
  simp_rw [sum_weighted_product_formula]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * bound_3)) (product_gamma_integrable D hγ hγ'),
    integral_const_mul, integral_const_mul, D.dense_system_measure_is_canonical (valid_params_probabilistic_independence_bounds.scaled_cardinality h), (valid_params_probabilistic_independence_bounds.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv h).1]
section section_name_24
variable {j : ℕ} {E : saturation_set → ZMod (p ^ j)}
private theorem first_component_satisfies_condition (D : dense_data_structure W) (η l : ℝ) : eqv_and_measurable_structure (constant_gamma_eta D η l j) :=
  weight_family_is_admissible fun _ ↦ indicator_measure_property η l
private theorem second_component_satisfies_condition (D : dense_data_structure W) (η l : ℝ) : eqv_and_measurable_structure (local_chart_structure_nonvanishing_interpolation D η l j) :=
  weight_family_is_admissible fun _ ↦ complement_satisfies_condition η l
private theorem components_sum_to_target (hE : proper_analytic_action_data E) : constant_gamma_eta D η l j E ⊞₂ local_chart_structure_nonvanishing_interpolation D η l j E = gamma_condition W E := by
  unfold constant_gamma_eta local_chart_structure_nonvanishing_interpolation
  rw [← (weight_family_linearity (fun _ ↦ indicator_measure_property η l) (fun _ ↦ complement_satisfies_condition η l) 0 hE).1,
    show ((fun _ : ℕ ↦ interval_indicator_probabilistic_independence_bounds_3 η l) + fun _ ↦ 1 - interval_indicator_probabilistic_independence_bounds_3 η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases indicator_binary_valued η l μ with h | h <;> simp [h], unit_weight_recovers_W hE]
private theorem components_orthogonal (hE : proper_analytic_action_data E) : fin_sum_inclusion (constant_gamma_eta D η l j E) (local_chart_structure_nonvanishing_interpolation D η l j E) = 0 := by
  unfold constant_gamma_eta local_chart_structure_nonvanishing_interpolation
  rw [(weight_family_linearity (fun _ ↦ indicator_measure_property η l) (fun _ ↦ complement_satisfies_condition η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases indicator_binary_valued η l μ with h | h <;> simp [h]
private theorem norm_sq_of_construction_eq_j_times_v (h : valid_params_probabilistic_independence_bounds p η l) (hE : proper_analytic_action_data E) : p_adic_norm_formula (constant_gamma_eta D η l j E) ^ 2 = j * log_ratio_expr η := by
  rw [← norm_sq_eq_sq_norm]
  unfold constant_gamma_eta
  rw [(weight_family_linearity (fun _ ↦ indicator_measure_property η l) (fun _ ↦ indicator_measure_property η l) 0 hE).2.2, D.dense_system_measure_is_canonical (valid_params_probabilistic_independence_bounds.scaled_cardinality
      h)]
  have e : ∀ μ, (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) * interval_indicator_probabilistic_independence_bounds_3 η l μ = interval_indicator_probabilistic_independence_bounds_3 η l μ := fun μ ↦ by
    rcases indicator_binary_valued η l μ with h | h <;> simp [h]
  simp only [e, (valid_params_probabilistic_independence_bounds.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem bilinear_form_of_construction_eq_norm_sq (D : dense_data_structure W) (η l : ℝ) (hE : proper_analytic_action_data E) : fin_sum_inclusion (gamma_condition W E) (local_chart_structure_nonvanishing_interpolation D η l j E) = p_adic_norm_formula
    (local_chart_structure_nonvanishing_interpolation D η l j E) ^ 2 := by
  rw [← norm_sq_eq_sq_norm, ← unit_weight_recovers_W (D := D) hE]
  unfold local_chart_structure_nonvanishing_interpolation
  rw [(weight_family_linearity (γ := fun _ ↦ 1) (fun _ ↦ measurable_bdd_above_on_Ico.const 1) (fun _ ↦ complement_satisfies_condition η l) 0 hE).2.2,
    (weight_family_linearity (fun _ ↦ complement_satisfies_condition η l) (fun _ ↦ complement_satisfies_condition η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases indicator_binary_valued η l μ with h | h <;> simp [h]
end section_name_24

section F
variable {j : ℕ} {A A' : divisibility_structure W j}
private theorem preserves_property_probabilistic_independence_bounds (hA : eqv_and_measurable_structure A) : eqv_and_measurable_structure (lift_one_plus A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := digit_projections_independent hL
  · simp only [lift_one_plus, smul_add_distributive, W_equivariance g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (indep_box_projection_eq hi (loc_implies_of_construction h0.1) (W_Z_satisfies_predicate h0.1) (hA.eqv.span_implies h1)).2 (hA.valid_implies_well_formed _ h1)
private theorem up_commutes_with_transform {n : ℕ} (h : j ≤ n) (A : divisibility_structure W j) : (lift_one_plus A).up (n + 1) = lift_one_plus (A.up n) := by
  funext L
  show gamma_condition W (distribution_concentration_property p 0 ∘ truncated_composition_in_kernel p (j + 1) ∘ L) ⊞₂ A (divide_to_zmod_p_pow_j p j ∘ truncated_composition_in_kernel p (j + 1) ∘ L) =
    gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ A (truncated_composition_in_kernel p j ∘ divide_to_zmod_p_pow_j p n ∘ L)
  simp only [Function.comp_def, digit_of_reduction (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), truncation_compatibility_convex_finset_sum_and_digit_independence_3 h]
private theorem additivity_and_independence_of_lifted_maps {L L' : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (pair_height_add L L')) {x y : W.M.F}
    (hx : stabilizer_of_coloring (divide_to_zmod_p_pow_j p j ∘ L) x) (hy : stabilizer_of_coloring (divide_to_zmod_p_pow_j p j ∘ L') y) :
    (gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ x) ⊞₂ (gamma_condition W (distribution_concentration_property p 0 ∘ L') ⊞₂ y) =
      gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    proper_analytic_action_data (pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (divide_to_zmod_p_pow_j p j ∘ L')) ∧
    Indep (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) (pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (divide_to_zmod_p_pow_j p j ∘ L')) := by
  let e := Equiv.ofBijective _ (digit_trunc_bijective (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L'))
    (E' := pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (divide_to_zmod_p_pow_j p j ∘ L'))).1
    (bijective_map_preserves_independent hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have iterated_deriv_eq := (indep_pair_iff_probabilistic_independence_bounds_3.1 hd).2.2
  have fx := hx.mono (array_satisfies_property_with_shift _ (divide_to_zmod_p_pow_j p j ∘ L'))
  have successor_x := hy.mono (Z_satisfies_property_with_shift (divide_to_zmod_p_pow_j p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(indep_pair_map_add_and_orthogonal iterated_deriv_eq).1]
  exact (pythagorean_indep_families hi (loc_implies_of_construction iterated_deriv_eq.1) (loc_implies_of_construction iterated_deriv_eq.2.1) ((indep_pair_map_add_and_orthogonal (W := W) iterated_deriv_eq).1 ▸ loc_implies_of_construction hd.1)
    ((W_Z_satisfies_predicate iterated_deriv_eq.1).mono (array_satisfies_property_with_shift _ _)) ((W_Z_satisfies_predicate iterated_deriv_eq.2.1).mono (Z_satisfies_property_with_shift _ _)) fx successor_x).2.2
private theorem transform_preserves_le (hA : Eqv A) (hF : Le A (gamma_condition W)) (hA' : Eqv A') (h : Le A A') : Le (lift_one_plus A)
    (lift_one_plus A') := by
  intro L L' h_reg_cond
  obtain ⟨κ, hκ⟩ := trunc_additive_cocycle (p := p) j
  have u := digit_projections_independent (indep_pair_iff_probabilistic_independence_bounds_3.1 h_reg_cond).1
  have successor_x := hA'.span_implies (digit_projections_independent (indep_pair_iff_probabilistic_independence_bounds_3.1 h_reg_cond).2.1).2.1
  have conjugation_linear_map_matrix_conjugation_and_sylvester_2 := additivity_and_independence_of_lifted_maps h_reg_cond (hA.span_implies u.2.1) successor_x
  have hUV := indep_pair_iff_probabilistic_independence_bounds_3.1 conjugation_linear_map_matrix_conjugation_and_sylvester_2.2.1
  have hU := (conjugation_linear_map_matrix_conjugation_and_sylvester_2.2.2.shift_associativity hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.apply_equiv_x hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : proper_analytic_action_data fun ω ↦ divide_to_zmod_p_pow_j p j (L ω) + κ (distribution_concentration_property p 0 (L ω)) (distribution_concentration_property p 0 (L' ω)) := h1
  have one_point_weighted_sum_probabilistic_independence_bounds := conjugation_linear_map_matrix_conjugation_and_sylvester_2.2.2.mono (fun _ _ ↦ id) (Z_satisfies_property_with_shift _ (divide_to_zmod_p_pow_j p j ∘ L'))
  unfold lift_one_plus
  rw [(additivity_and_independence_of_lifted_maps (pairwise_indep_sum h_reg_cond) (hA.span_implies (digit_projections_independent (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum h_reg_cond)).1).2.1)
      successor_x).1, conjugation_linear_map_matrix_conjugation_and_sylvester_2.1,
    W_eq_of_mutual_equiv (Z := pair_height_add (distribution_concentration_property p 0 ∘ fun ω ↦ L ω + L' ω) (distribution_concentration_property p 0 ∘ L')) (Z' := pair_height_add (distribution_concentration_property p 0 ∘ L)
        (distribution_concentration_property p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [pair_height_add, digit_zero_additive_probabilistic_independence_bounds_3]) fun _ _ e ↦ by
        simp only [pair_height_add, Prod.mk.injEq, Function.comp_apply, digit_zero_additive_probabilistic_independence_bounds_3] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show divide_to_zmod_p_pow_j p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (divide_to_zmod_p_pow_j p j (L ω) + κ (distribution_concentration_property p 0 (L ω)) (distribution_concentration_property p 0 (L'
        ω))) +
      (divide_to_zmod_p_pow_j p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (Z_satisfies_property_with_shift _ _)⟩),
    (dist_add_indep_eq (h2.shift_associativity one_point_weighted_sum_probabilistic_independence_bounds).2 (loc_implies_of_construction one_point_weighted_sum_probabilistic_independence_bounds.1) (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1) ((hA.span_implies h1).mono (array_satisfies_property_with_shift _ _))
      (successor_x.mono (Z_satisfies_property_with_shift _ _))).2,
    (dist_add_indep_eq conjugation_linear_map_matrix_conjugation_and_sylvester_2.2.2 (loc_implies_of_construction one_point_weighted_sum_probabilistic_independence_bounds.1) (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1) ((hA.span_implies u.2.1).mono (array_satisfies_property_with_shift _ _)) (successor_x.mono
        (Z_satisfies_property_with_shift _ _))).2]
  exact congrArg (· ⊞₂ _) (indep_shift_invariance hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (array_satisfies_property_with_shift _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem G_well_defined_at_zero (h : valid_params_probabilistic_independence_bounds p η l) : good_function_structure_probabilistic_independence_bounds D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ smul_zero_eq_zero_indexed_family_kernel_3 g, fun _ _ ↦ zero_is_in_cone⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : constant_gamma_eta D η l 0 E = 0 := by unfold constant_gamma_eta digit_weighted_sum; rw [Finset.range_zero, finsum_empty_is_zero]
    rw [e]; exact busemann_parallel_from_shifted_eq (t := 0)        rfl
  · simp
namespace good_function_structure_probabilistic_independence_bounds
variable (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem norm_sq_of_G_eq_j_times_v {E} (hE : proper_analytic_action_data E) : p_adic_norm_formula (G E) ^ 2 = j * log_ratio_expr η := by
  rw [(hG.Z_satisfies_relation E hE).measure_m_equals_opaque_constant.2.1]; exact norm_sq_of_construction_eq_j_times_v h hE
theorem G_decomposition_and_orthogonality {E} (hE : proper_analytic_action_data E) : G E ⊞₂ local_chart_structure_nonvanishing_interpolation D η l j E = gamma_condition W E ∧ fin_sum_inclusion (G E) (local_chart_structure_nonvanishing_interpolation D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_basis_x hE
  have X := main_decomposition_properties (D := D) hE hB
  have h0 : fin_sum_inclusion (G E) (local_chart_structure_nonvanishing_interpolation D η l j E) = 0 := le_antisymm ((busemann_parallel_dist_comparison X.1 (X.2.2.2.1 _ fun _ ↦
      indicator_measure_property η l)
    (X.2.2.2.1 _ fun _ ↦ complement_satisfies_condition η l) (hG.Z_satisfies_relation E hE) (busemann_parallel_from_shifted_eq (t := 0) rfl)).1.trans_eq
        (components_orthogonal hE))
    (nonneg_pairing_probabilistic_independence_bounds_3 hG.Z_is_equivalence hG.flat hE (((second_component_satisfies_condition D η l).eqv.span_implies hE).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1))
  have e1 := norm_sq_expansion (G E) (local_chart_structure_nonvanishing_interpolation D η l j E)
  have e2 := norm_sq_expansion (constant_gamma_eta D η l j E) (local_chart_structure_nonvanishing_interpolation D η l j E)
  rw [components_sum_to_target hE, components_orthogonal hE, norm_sq_of_construction_eq_j_times_v h hE] at e2
  rw [hG.norm_sq_of_G_eq_j_times_v h hE, h0] at e1
  refine ⟨(op_characterization ?_ ?_).symm, h0⟩
  · nlinarith [norm_nonneg_normed_cone_structure_3 (gamma_condition W E), norm_nonneg_normed_cone_structure_3 (G E ⊞₂ local_chart_structure_nonvanishing_interpolation D η l j E)]
  · linarith [hG.mass E hE, bilinear_form_of_construction_eq_norm_sq D η l hE]
theorem eval_le_constant_bound : Le G (gamma_condition W) :=
  le_respects_pointwise_eq (le_add_equiv_sections hG.Z_is_equivalence hG.Z_is_equivalence.eqv (second_component_satisfies_condition D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.G_decomposition_and_orthogonality h hE).1
omit h hG in
private theorem lifted_G_le {n : ℕ} (hn : j ≤ n) :
    Le (fun E : saturation_set → ZMod (p ^ n) => gamma_condition W (truncated_composition_in_kernel p j ∘ E)) (gamma_condition W) := by
  intro E E' h
  show gamma_condition W (truncated_composition_in_kernel p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ gamma_condition W E' = gamma_condition W (truncated_composition_in_kernel p j ∘ E) ⊞₂ gamma_condition W E'
  rw [← (indep_pair_map_add_and_orthogonal ((indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum h)).2.2.mono (Y := truncated_composition_in_kernel p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (truncated_composition_in_kernel p j) e) fun _ _ e ↦ e)).1, ← (indep_pair_map_add_and_orthogonal ((indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2.mono
      (Y := truncated_composition_in_kernel p j ∘ E) (fun _ _ e ↦ congrArg (truncated_composition_in_kernel p j) e) fun _ _ e ↦ e)).1]
  exact W_eq_of_mutual_equiv (fun _ _ e ↦ by simp_all [pair_height_add, reduction_additive hn]) fun _ _ e ↦ by
    simp only [pair_height_add, Prod.mk.injEq, Function.comp_apply, reduction_additive hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem lifted_G_decomposition_and_independence {n : ℕ} (hn : j ≤ n) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    gamma_condition W E = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.range n \ Finset.range j) E) ⊞₂ gamma_condition W (truncated_composition_in_kernel p j ∘ E) ∧
      Indep (zmod_pow_equiv_digit_decomposition p (Finset.range n \ Finset.range j) E) (truncated_composition_in_kernel p j ∘ E) := by
  have hi := (partial_sums_independent (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (digit_family_approximates_sufficient fun ω ω' h ↦ (truncation_iff_low_digits_agree hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(W_eq_of_mutual_equiv (Z' := pair_height_add (zmod_pow_equiv_digit_decomposition p (Finset.range n \ Finset.range j) E) (truncated_composition_in_kernel p j ∘ E))
    (fun ω ω' e ↦ digits_determine_zmod fun i hi' ↦ ?_) fun _ _ e ↦ by unfold zmod_pow_equiv_digit_decomposition; simp [e]).trans (indep_pair_map_add_and_orthogonal
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (truncation_iff_low_digits_agree hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem G_up_properties {n : ℕ} (hn : j ≤ n) : eqv_and_measurable_structure (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (gamma_condition W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, proper_analytic_action_data E → fin_sum_inclusion (gamma_condition W E) (G.up n E) = j * log_ratio_expr η) ∧
    ∀ E, proper_analytic_action_data E → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (G.up n E) (digit_weighted_sum D n (fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0)
        E) := by
  have b := reduction_injective_probabilistic_independence_bounds (p := p) hn
  have hr : ∀ {E : saturation_set → ZMod (p ^ n)}, proper_analytic_action_data E → proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) := (·.comp b)
  refine ⟨bounded_composition_convex_finset_sum_and_digit_independence hG.Z_is_equivalence b, le_preserved_under_additive_map hG.flat b (reduction_additive hn), (le_preserved_under_additive_map (hG.eval_le_constant_bound h) b (reduction_additive
      hn)).trans
    (hG.Z_is_equivalence.eqv.comp b) (bounded_composition_convex_finset_sum_and_digit_independence constant_map_is_equimeasurable b) W_is_equiv (lifted_G_le hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold divisibility_structure.up
    rw [← hG.unit (reduction_preserves_units hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [residue_map_multiplicative_valuation_subring_residue_4 hn]
  · obtain ⟨e, hi⟩ := lifted_G_decomposition_and_independence (W := W) hn hE
    rw [e, inner_bary_indep hi (loc_implies_of_construction hi.1) (W_Z_satisfies_predicate hi.1) (W_Z_satisfies_predicate hi.2.1) (hG.Z_is_equivalence.eqv.span_implies (hr hE))]
    exact hG.mass _ (hr hE)
  · have := equivalence_preserved_under_extension hn hE (hG.Z_is_equivalence.eqv.span_implies (hr hE)) ((first_component_satisfies_condition D η l).eqv.span_implies (hr hE)) (hG.Z_satisfies_relation _ (hr
      hE))
    rwa [show constant_gamma_eta D η l j (truncated_composition_in_kernel p j ∘ E) = _ from distribution_up_truncation hn (fun _ ↦ indicator_measure_property η l) hE] at this
theorem transform_G_has_property : eqv_and_measurable_structure (lift_one_plus G) :=
  preserves_property_probabilistic_independence_bounds hG.Z_is_equivalence
theorem transform_G_decomposition {L} (hL : proper_analytic_action_data L) : lift_one_plus G L ⊞₂ has_relatively_compact_range D η l j L = gamma_condition W L := by
  obtain ⟨h0, h1, hi⟩ := digit_projections_independent hL
  unfold lift_one_plus has_relatively_compact_range
  rw [← (dist_add_indep_eq hi (loc_implies_of_construction h0.1) (W_Z_satisfies_predicate h0.1) (hG.Z_is_equivalence.eqv.span_implies h1)
      ((second_component_satisfies_condition D η l).eqv.span_implies h1)).2, (hG.G_decomposition_and_orthogonality h h1).1, full_split_at_top_level hL]
theorem transform_G_norm_and_bilinear_form {L} (hL : proper_analytic_action_data L) : fin_sum_inclusion (gamma_condition W L) (lift_one_plus G L) = Real.log p + j * log_ratio_expr η ∧
    p_adic_norm_formula (lift_one_plus G L) ^ 2 = Real.log p + j * log_ratio_expr η := by
  obtain ⟨h0, h1, hi⟩ := digit_projections_independent hL
  have hH : p_adic_norm_formula (gamma_condition W (distribution_concentration_property p 0 ∘ L)) ^ 2 = Real.log p := by rw [norm_sq_W_eq_H h0.1, h0.H, ZMod.card]
  have hN := inner_indep_families_zero hi (loc_implies_of_construction h0.1) (W_Z_satisfies_predicate h0.1) (hG.Z_is_equivalence.eqv.span_implies h1)
  have h2 : is_nonpositive_on_special_set (gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ gamma_condition W (distribution_concentration_property p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (gamma_condition W (distribution_concentration_property p 0 ∘ L)), op_smul_add]; exact (loc_implies_of_construction h0.1).smul _
  unfold lift_one_plus
  constructor
  · rw [full_split_at_top_level hL, (pythagorean_indep_families hi (loc_implies_of_construction h0.1) (loc_implies_of_construction h0.1) h2 (W_Z_satisfies_predicate h0.1) (W_Z_satisfies_predicate h0.1)
      (W_Z_satisfies_predicate h1.1) (hG.Z_is_equivalence.eqv.span_implies h1)).2.1, norm_sq_eq_sq_norm, hH, hG.mass _ h1]
  · rw [norm_sq_expansion, hH, hG.norm_sq_of_G_eq_j_times_v h h1, hN]; ring
theorem gauss_sum_unit_mul_invariance (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : proper_analytic_action_data L) : lift_one_plus G (fun ω => β * L ω) = lift_one_plus G
    L := by
  obtain ⟨h0, h1, hi⟩ := digit_projections_independent hL
  obtain ⟨κ, hκ⟩ := trunc_mul_cocycle j β.1
  let u := (reduction_preserves_units (Nat.le_succ j) β.isUnit).unit
  unfold lift_one_plus
  rw [show distribution_concentration_property p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ distribution_concentration_property p 0 (β : ZMod (p ^ (j +
      1))) * (distribution_concentration_property p 0 ∘ L) ω from
      funext fun _ ↦ digit_zero_multiplicative_probabilistic_independence_bounds_3 _ _, dense_module_embedding.scalar_invariance_eval ((isUnit_iff_coeff_zero_ne _).1 β.isUnit),
    show divide_to_zmod_p_pow_j p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * divide_to_zmod_p_pow_j p j (L ω) + κ ((distribution_concentration_property
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), indep_shift_invariance hG.Z_is_equivalence.eqv (hG.eval_le_constant_bound h) (E := fun ω ↦ u.1 * divide_to_zmod_p_pow_j p j (L ω))
          (bijective_map_preserves_independent h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem gauss_sum_le_self : Le (lift_one_plus G) (lift_one_plus G) :=
  transform_preserves_le hG.Z_is_equivalence.eqv (hG.eval_le_constant_bound h) hG.Z_is_equivalence.eqv hG.flat
omit h hG in
private theorem modified_gauss_sum_property (D : dense_data_structure W) (η l : ℝ) (j : ℕ) : eqv_and_measurable_structure (has_relatively_compact_range D η l j) :=
  bounded_composition_convex_finset_sum_and_digit_independence (second_component_satisfies_condition D η l) (lift_of_lift_eq_self j)
theorem gauss_sum_le_W_bound : Le (lift_one_plus G) (gamma_condition W) :=
  le_respects_pointwise_eq (le_add_equiv_sections (hG.transform_G_has_property h) (hG.transform_G_has_property h).eqv
    (modified_gauss_sum_property D η l j).eqv
    (hG.gauss_sum_le_self h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.transform_G_decomposition h hL
theorem gauss_sum_shift_by_p {L L' : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (pair_height_add L L')) :
    lift_one_plus G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      lift_one_plus G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, h_prob_bound_4, total_index_bound⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := distribution_concentration_property p 0 ∘ L) (E' := pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (truncated_composition_in_kernel p j ∘
      L'))).1
    (bijective_map_preserves_independent (approximation_mapsto_under_morphisms hL (equiv_is_measurable (.ofBijective _ (digit_trunc_bijective j)))
      (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_bound_4
  have cubic_polynomial_derivation_existence_localization := (hG.Z_is_equivalence.eqv.span_implies u.2.1).mono (Z_satisfies_property_with_shift (divide_to_zmod_p_pow_j p j ∘ L) _)
  unfold lift_one_plus divisibility_structure.up
  rw [show distribution_concentration_property p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = distribution_concentration_property p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_eq_mul_p, (trunc_up_complement j _ _).2]; rfl,
    show divide_to_zmod_p_pow_j p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (divide_to_zmod_p_pow_j p j ∘ L) ω + (truncated_composition_in_kernel p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_eq_mul_p, (trunc_up_complement j _ _).1]; rfl,
    ← (dist_add_indep_eq total_index_bound (loc_implies_of_construction total_index_bound.1) (W_Z_satisfies_predicate total_index_bound.1) ((hG.Z_is_equivalence.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum
        h_prob_bound_4)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) cubic_polynomial_derivation_existence_localization).2, hG.flat _ _ h_prob_bound_4,
    (dist_add_indep_eq total_index_bound (loc_implies_of_construction total_index_bound.1) (W_Z_satisfies_predicate total_index_bound.1) ((hG.Z_is_equivalence.eqv.span_implies u.1).mono (array_satisfies_property_with_shift _ _)) cubic_polynomial_derivation_existence_localization).2]
theorem gauss_sum_mixed_properties {L} (hL : proper_analytic_action_data L) : fin_sum_inclusion (lift_one_plus G L) (G.up (j + 1) L) = j * log_ratio_expr η ∧
    fin_sum_inclusion (has_relatively_compact_range D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, is_nonpositive_on_special_set (a • lift_one_plus G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨fin_n_vector, zeta_norm_bounds, linear_combination_ofR, -, multiplicative_theta_operator_algebra, -⟩ := hG.G_up_properties h (Nat.le_succ j)
  have fN := hG.transform_G_has_property h
  have cN := modified_gauss_sum_property D η l j
  have h1 := quadratic_bound_via_local_section (δ := 0) (f := id) fin_n_vector
    (le_respects_pointwise_eq linear_combination_ofR (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (gamma_condition W E)).symm)
    hL.1 hL (fN.eqv.span_implies hL) (le_zero_section_eval hG.up_le_lift_one_plus hL)
  have h2 := nonneg_pairing_probabilistic_independence_bounds_3 fin_n_vector zeta_norm_bounds hL ((cN.eqv.span_implies hL).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hL.1)
  have h3 := additive_pairing (G.up (j + 1) L) (lift_one_plus G L) (has_relatively_compact_range D η l j L)
  rw [hG.transform_G_decomposition h hL, hermitian_trace_form_symmetric _ (gamma_condition W L), multiplicative_theta_operator_algebra L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show p_adic_norm_formula (G.up (j + 1) L) ^ 2 = j * log_ratio_expr η from
    hG.norm_sq_of_G_eq_j_times_v h (hL.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := exists_basis_x hL
  have mv_poly_int_to_complex_reindex := (fN.eqv.span_implies hL).on hB.ge
  obtain ⟨ho, pow_le_house_pow, c_choice_2, hk⟩ := swap_sum_components ⟨fN.valid_implies_well_formed L hL, mv_poly_int_to_complex_reindex⟩ ⟨cN.valid_implies_well_formed L hL, (cN.eqv.span_implies hL).on hB.ge⟩
    ((hG.transform_G_decomposition h hL).trans hB.top.symm)
  refine ⟨by rw [hermitian_trace_form_symmetric]; linarith, by rw [hermitian_trace_form_symmetric]; linarith, fun a b ↦ ?_⟩
  rw [op_commutativity]
  refine (normed_add_smul_orthogonal_both ho ⟨fN.valid_implies_well_formed L hL, mv_poly_int_to_complex_reindex.field_ext_property_implies⟩ ⟨pow_le_house_pow, c_choice_2.field_ext_property_implies⟩ ((fin_n_vector.valid_implies_well_formed L hL).smul b)
    ((hk _ ((bounded_fixed_set_nonempty_closed B).1.smul b _ ((fin_n_vector.eqv.span_implies hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, inner_smul_left_nnreal, inner_smul_left_nnreal, inner_smul_left_nnreal, hermitian_trace_form_symmetric _ (gamma_condition W L), multiplicative_theta_operator_algebra L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem modified_gauss_sum_property_global : eqv_and_measurable_structure (has_relatively_compact_range D η l j) :=
  modified_gauss_sum_property D η l j
theorem gauss_sum_W_pairing {L} (hL : proper_analytic_action_data L) : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (lift_one_plus G L) (digit_weighted_with_piecewise_gamma D η l j 1 1 L) ∧
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (G.up (j + 1) L) (digit_weighted_with_piecewise_gamma D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := digit_projections_independent hL
  refine ⟨?_, ?_⟩
  · rw [(weighted_sum_recurrence hL).1, show digit_weighted_with_piecewise_gamma D η l j 1 1 L = gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ constant_gamma_eta D η l j (divide_to_zmod_p_pow_j p j ∘ L) by
      rw [digit_weighted_with_piecewise_gamma, distribution_succ_recursive (weighted_function_satisfies_condition (γ := 1) (.const 1)) hL, show piecewise_weight_coefficient η l j 1 1
          0 = 1 by
        funext μ; simp only [piecewise_weight_coefficient, Pi.add_apply]; rcases indicator_binary_valued η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi ↦ congrArg (D.convolution_decomposition_under_partition · _) (funext fun μ ↦ by
        simp only [piecewise_weight_coefficient, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact lift_additive_approximation hi (loc_implies_of_construction h0.1) (W_Z_satisfies_predicate h0.1) (weighted_sum_satisfies_probabilistic_independence_bounds h1) (hG.Z_is_equivalence.eqv.span_implies h1) ((first_component_satisfies_condition D η
        l).eqv.span_implies h1) _
      (hG.Z_satisfies_relation _ h1)
  · convert (hG.G_up_properties h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold digit_weighted_with_piecewise_gamma; congr 1; funext i μ; simp only [piecewise_weight_coefficient, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem lifted_gauss_sum_bound {G' : divisibility_structure W (j + 1)} (hG' : eqv_and_measurable_structure G') (hF : Le G' (gamma_condition W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (lift_one_plus G)) : Le (G'.up (j + 2)) (lift_one_plus G') := by
  obtain ⟨fin_n_vector, -, linear_combination_ofR, -⟩ := hG.G_up_properties h (Nat.le_succ j)
  have h' : Le ((lift_one_plus G).up (j + 1 + 1)) (lift_one_plus G') := by
    rw [up_commutes_with_transform (Nat.le_succ j) G]; exact transform_preserves_le fin_n_vector.eqv linear_combination_ofR hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ (j + 1))))
    (bounded_composition_convex_finset_sum_and_digit_independence (hG.transform_G_has_property h) (reduction_injective_probabilistic_independence_bounds (Nat.le_succ (j + 1)))) (preserves_property_probabilistic_independence_bounds hG').eqv
    (le_preserved_under_additive_map h₂ (reduction_injective_probabilistic_independence_bounds (Nat.le_succ (j + 1))) (reduction_additive (Nat.le_succ (j + 1)))) h'
end good_function_structure_probabilistic_independence_bounds

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
