module

public import Proofs.finite_moment_bound
public import Proofs.conditional_flow_lipschitz
import Proofs.independent_pair_maps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

abbrev reduction_structure_residue_map_module_structure (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : Type := (product_finite_type → ZMod (p ^ j)) → W.M.F
def taylor_expand_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : reduction_structure_residue_map_module_structure W j := fun E => box_finset_sum (Finset.range j) fun i => algebraic_zeros_property W (subgroup_map p i ∘ E)
def box_sum_with_base (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) (B : partition_block) : reduction_structure_residue_map_module_structure W j := fun E =>
  box_finset_sum (Finset.range j) fun i => algebraic_zeros_property W (fun ω => (E ω).val / p ^ i) ⊞₂ B.int_neg_primrec W
def digit_weighted_sum (D : dense_data_structure W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : reduction_structure_residue_map_module_structure W j := fun E =>
  box_finset_sum (Finset.range j) fun i => D.convolution_identity_D (γ i) (zmod_digit_extraction p i ∘ E)
abbrev reduction_structure_residue_map_module_structure.up {j : ℕ} (n : ℕ) (x : reduction_structure_residue_map_module_structure W j) : reduction_structure_residue_map_module_structure W n := fun E => x (subgroup_map p j ∘ E)
def lift_one_plus {j : ℕ} (G : reduction_structure_residue_map_module_structure W j) : reduction_structure_residue_map_module_structure W (j + 1) := fun L => algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ G (zmod_divide_by_p p j ∘ L)
variable (D : dense_data_structure W) (η l : ℝ)
def constant_gamma_eta (j : ℕ) : reduction_structure_residue_map_module_structure W j := digit_weighted_sum D j fun _ => interval_indicator_probabilistic_independence_bounds_2 η l
def construction_data_bounded_families_cusp_forms (j : ℕ) : reduction_structure_residue_map_module_structure W j := digit_weighted_sum D j fun _ => 1 - interval_indicator_probabilistic_independence_bounds_2 η l
def prime_ideal_containment_set (j : ℕ) : reduction_structure_residue_map_module_structure W (j + 1) := fun L => construction_data_bounded_families_cusp_forms D η l j (zmod_divide_by_p p j ∘ L)
def piecewise_gamma_weight (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • interval_indicator_probabilistic_independence_bounds_2 η l else 0) + (if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) else 0) + if i = j then γ * interval_indicator_probabilistic_independence_bounds_2 η l else 0
def bound_sum_involving_T6 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : reduction_structure_residue_map_module_structure W (j + 1) := digit_weighted_sum D (j + 1) (piecewise_gamma_weight η l j ϱ γ)

structure good_basis_data (j : ℕ) (G : reduction_structure_residue_map_module_structure W j) : Prop where
  Z_equiv : eqv_and_measurable_structure G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, proper_analytic_action_data E → G (fun ω => β * E ω) = G E
  flat : Le G G
  of_target : ∀ E, proper_analytic_action_data E → witt_congruence_pair (taylor_expand_map W j E) (G E) (constant_gamma_eta D η l j E)
  mass : ∀ E, proper_analytic_action_data E → inner_product_def (algebraic_zeros_property W E) (G E) = j * eval_option_pl_u η
  up_le_lift_one_plus : Le (G.up (j + 1)) (lift_one_plus G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open convex_finset_sum_and_digit_independence
private theorem range_subset_of_mem_range {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem digit_projection_d_apply {j i : ℕ} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_condition p γ) : stabilizer_of_fixed_point (zmod_digit_extraction p i ∘ E) (D.convolution_identity_D γ (zmod_digit_extraction p i ∘ E)) := (D.eqv γ hγ).holds_operator_norm_indicator_properties (independence_coeff_preserved hE hi)
omit [W.IsDense] in
private theorem equidistribution_implies {j : ℕ} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : stabilizer_of_fixed_point E (taylor_expand_map W j E) :=
  (config_range_nonempty_closed E).1.box_finset_sum fun _ _ => (satisfies_probabilistic_independence_bounds_2 (hE.1.comp _)).mono (relation_composition_right _ E)

theorem base_and_box_sum_properties {j : ℕ} {B : partition_block} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hB : B.Is E) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (taylor_expand_map W j E) (box_sum_with_base W j B E) ∧ (is_nonpositive_on_special_set (taylor_expand_map W j E) ∧ stabilizer_of_fixed_point E (taylor_expand_map W j E)) ∧
      (is_nonpositive_on_special_set (box_sum_with_base W j B E) ∧ B.is_pull_family (box_sum_with_base W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_condition p (γ i)) → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (taylor_expand_map W j E) (box_sum_with_base W j B E) (digit_weighted_sum D j γ E)) ∧
      ∀ y, B.exists_nonvanishing_homogeneous W y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (taylor_expand_map W j E) (box_sum_with_base W j B E) y := by
  have subring_of_pairs := fun i (hi : i ∈ Finset.range j) => partition_sum_decomposition_convex_finset_sum_and_digit_independence (W := W) hE hB (range_subset_of_mem_range hi)
    (truncated_value_equals_digit_sum_range (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.int_neg_primrec W) (quotient_equals_digit_sum_complement (Finset.mem_range.1 hi).le))
  obtain ⟨H_dominates_image, phi_satisfies_property, nonpos_on_special, lift_preserves⟩ := finset_sum_complement_pair (Finset.range j) (fun i hi => (subring_of_pairs i hi).1)
    (fun i hi k hk => by
      obtain ⟨H_dominates_image, -, -, digit, neg, -⟩ := subring_of_pairs i hi
      have mem := fun s => digit_sum_in_convex_hull hE (s := s) (complement_pair_convex H_dominates_image) fun a ha => digit a ha _ (satisfies_probabilistic_independence_bounds_2 (hE.1.comp _))
      rw [truncated_value_equals_digit_sum_range (Finset.mem_range.1 hk).le, quotient_equals_digit_sum_complement (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range_subset_of_mem_range hk), sieve_parameter_conditions.box H_dominates_image (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (subring_of_pairs i hi).2.1) fun i hi => (subring_of_pairs i hi).2.2.1
  have f_h_orthogonality_nonzero_coeff : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (taylor_expand_map W j E) (box_sum_with_base W j B E) := H_dominates_image
  refine ⟨H_dominates_image, ⟨phi_satisfies_property, equidistribution_implies hE⟩, ⟨nonpos_on_special, (ball_nonempty_closed B).1.box_finset_sum fun i _ => (ball_nonempty_closed B).1.box _ ?_ _ B.top_and.2⟩,
    fun γ hγ => (f_h_orthogonality_nonzero_coeff.step_decomposition_iff _).2 (lift_preserves _ fun i hi => ?_),
    fun y hy => (f_h_orthogonality_nonzero_coeff.step_decomposition_iff _).2 (lift_preserves _ fun i hi => (subring_of_pairs i hi).2.2.2.2.2 y hy)⟩
  · have fn := relation_composition_right (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((satisfies_probabilistic_independence_bounds_2 (hE.1.pair_is_dependent fn)).mono fn).on hB.ge
  · exact (complement_pair_convex (subring_of_pairs i hi).1).box_finset_sum fun a ha => (subring_of_pairs i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (digit_projection_d_apply hE (Finset.mem_range.1 ha) (hγ a))
theorem base_is_equidistributed (j : ℕ) : Eqv (taylor_expand_map W j) := fun g E hE => by
  rw [taylor_expand_map, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => group_action_on g (hE.1.comp _)

private theorem digit_projections_independent {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    proper_analytic_action_data (zmod_digit_extraction p 0 ∘ L) ∧ proper_analytic_action_data (zmod_divide_by_p p j ∘ L) ∧ Indep (zmod_digit_extraction p 0 ∘ L) (zmod_divide_by_p p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 (bijective_image_preserves_property hL (digit_carry_pair_bijective j))
private theorem shift_compose_shift_succ {j : ℕ} (i : ℕ) (L : product_finite_type → ZMod (p ^ (j + 1))) :
    zmod_digit_extraction p i ∘ zmod_divide_by_p p j ∘ L = zmod_digit_extraction p (i + 1) ∘ L := funext fun _ => digit_shift_by_carry i j _
omit [W.IsDense] in
private theorem measure_decompose_succ {i j : ℕ} (hi : i ≤ j) {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    algebraic_zeros_property W (subgroup_map p (i + 1) ∘ L) = algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ algebraic_zeros_property W (subgroup_map p i ∘ zmod_divide_by_p p j ∘ L) := by
  rw [← (independent_gaussian_additivity ((digit_projections_independent hL).2.2.mono (fun _ _ e => e) (relation_composition_right _ _))).1]
  refine invariant_under_mutual_refinement (fun _ _ e => (truncation_iff_digits_agree (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, digit_shift_by_carry] using (truncation_iff_digits_agree hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (truncation_iff_digits_agree (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((truncation_iff_digits_agree hi).2 fun a ha => by
      simpa only [Function.comp, digit_shift_by_carry] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem measure_split_zero_proj {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    algebraic_zeros_property W L = algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ algebraic_zeros_property W (zmod_divide_by_p p j ∘ L) := by
  simpa only [Function.comp_def, cast_zmod_refl] using measure_decompose_succ (W := W) le_rfl hL

theorem cumulative_measure_recurrence_probabilistic_independence_bounds {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    taylor_expand_map W (j + 1) L = (j : ℝ≥0) • algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ taylor_expand_map W j (zmod_divide_by_p p j ∘ L) ∧
    taylor_expand_map W (j + 1) L = taylor_expand_map W j (subgroup_map p j ∘ L) ⊞₂ algebraic_zeros_property W (subgroup_map p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := exists_product_closed_set_for_digits (W := W) hL
  have low : ∀ i < j + 1, algebraic_zeros_property W (subgroup_map p i ∘ L) ∈ 𝒦 := fun i hi =>
    truncated_value_equals_digit_sum_range (W := W) (E := L) hi.le ▸ digit_sum_in_convex_hull hL (cone_mem_cone flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, algebraic_zeros_property W (subgroup_map p i ∘ zmod_divide_by_p p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [truncated_value_equals_digit_sum_range (Finset.mem_range.1 hi).le]
    exact digit_sum_in_convex_hull (digit_projections_independent hL).2.1 (cone_mem_cone flat)
      (fun a ha => shift_compose_shift_succ a L ▸ digit (a + 1) (by omega)) (range_subset_of_mem_range hi)
  constructor
  · rw [taylor_expand_map, range_sum_succ_decompose_head flat low, truncated_value_equals_digit_sum_range (Nat.zero_le _), Finset.range_zero, digit_sum_empty_is_zero, midpoint_zero_left,
      finsum_congr_probabilistic_independence_bounds fun i hi => measure_decompose_succ (Finset.mem_range.1 hi).le hL,
      finsum_distrib flat (fun _ _ => digit 0 (by omega)) high, constant_sum_scalar flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [taylor_expand_map, range_sum_succ_decompose flat low]
    refine congrArg (· ⊞₂ _) (finsum_congr_probabilistic_independence_bounds fun i hi => congrArg _ (funext fun ω => ?_))
    exact (cast_zmod_transitive (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem exists_compact_containment (D : dense_data_structure W) {j : ℕ} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ γ, measurable_bdd_above_condition p γ → ∀ i < j, D.convolution_identity_D γ (zmod_digit_extraction p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, is_nonpositive_on_special_set x :=
  let ⟨𝒦, flat, mem, phi_satisfies_property, _⟩ := D.flat (multivariate_unit_transfer hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (phi_satisfies_property x hx).1⟩

theorem weighted_measure_well_defined {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_condition p (γ i)) : eqv_and_measurable_structure (digit_weighted_sum D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [digit_weighted_sum, smul_finsum_x]
    exact finsum_congr_probabilistic_independence_bounds fun i hi => D.eqv _ (h i) g _ (independence_coeff_preserved hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, phi_satisfies_property⟩ := exists_compact_containment D hE
    exact phi_satisfies_property _ ((cone_mem_cone flat).box_finset_sum fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem weighted_measure_linearity {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_condition p (γ i)) (h' : ∀ i, measurable_bdd_above_condition p (γ' i)) (c : ℝ≥0)
    {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : digit_weighted_sum D j (γ + γ') E = digit_weighted_sum D j γ E ⊞₂ digit_weighted_sum D j γ' E ∧
      digit_weighted_sum D j (c • γ) E = c • digit_weighted_sum D j γ E ∧
      inner_product_def (digit_weighted_sum D j γ E) (digit_weighted_sum D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_compact_containment D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => independence_coeff_preserved hE (Finset.mem_range.1 hi)
  unfold digit_weighted_sum
  refine ⟨?_, ?_, ?_⟩
  · rw [← finsum_distrib flat m m']
    exact finsum_congr_probabilistic_independence_bounds fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [finsum_smul_distrib_probabilistic_independence_bounds]
    exact finsum_congr_probabilistic_independence_bounds fun i hi => D.smul (h i) (u i hi) c
  · rw [midpoint_eval_additive flat ((cone_mem_cone flat).box_finset_sum m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dist_symm_normed_cone_structure, midpoint_eval_additive flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, dist_symm_normed_cone_structure, D.up_n_eq_low_iff (h i) (h' i) (u i hi)]
    intro k hk hki
    exact inner_prod_independent_families (distinct_digits_independent hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.Z_equiv (h' i)).phi_satisfies_property _ (u i hi)) ((D.eqv _ (h' i)).holds_operator_norm_indicator_properties (u i hi)) ((D.eqv _ (h k)).holds_operator_norm_indicator_properties (u k hk))
theorem weighted_measure_ones_equals_plain {j : ℕ} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : digit_weighted_sum D j (fun _ => 1) E = algebraic_zeros_property W E := by
  obtain ⟨𝒦, flat, digit⟩ := exists_product_closed_set_for_digits (W := W) hE
  rw [full_digit_sum_equals_E, digit_sum_as_product_measure hE flat digit subset_rfl]
  exact finsum_congr_probabilistic_independence_bounds fun i hi => D.one _ (independence_coeff_preserved hE (Finset.mem_range.1 hi))
theorem weighted_measure_up_compatibility {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) {E : product_finite_type → ZMod (p ^ n)}
    (hE : proper_analytic_action_data E) : (digit_weighted_sum D j γ).up n E = digit_weighted_sum D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_compact_containment D hE
  unfold reduction_structure_residue_map_module_structure.up digit_weighted_sum
  beta_reduce
  rw [range_sum_truncate_zeros flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.zero_2 (independence_coeff_preserved hE hi')]]
  refine finsum_congr_probabilistic_independence_bounds fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => digit_invariant_under_lift (Finset.mem_range.1 hi) h _)
private theorem weighted_measure_succ_decompose {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) {L : product_finite_type → ZMod (p ^ (j + 1))}
    (hL : proper_analytic_action_data L) : digit_weighted_sum D (j + 1) γ L =
      D.convolution_identity_D (γ 0) (zmod_digit_extraction p 0 ∘ L) ⊞₂ digit_weighted_sum D j (fun i => γ (i + 1)) (zmod_divide_by_p p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_compact_containment D hL
  unfold digit_weighted_sum
  simp only [shift_compose_shift_succ]
  exact range_sum_succ_decompose_head flat fun i hi => mem _ (hγ i) i hi
theorem approx_preserved_under_up_map {j n : ℕ} (h : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) {x x' : W.M.F}
    (hx : stabilizer_of_fixed_point (subgroup_map p j ∘ E) x) (hx' : stabilizer_of_fixed_point (subgroup_map p j ∘ E) x') (hn : witt_congruence_pair (taylor_expand_map W j (subgroup_map p j ∘ E)) x x') :
    witt_congruence_pair (taylor_expand_map W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, cast_zmod_refl] using hn
  | succ n h ih =>
    have h_k_exists_2 : proper_analytic_action_data (subgroup_map p n ∘ E) := hE.comp (lift_map_is_injective n.le_succ)
    have e : subgroup_map p j ∘ E = subgroup_map p j ∘ subgroup_map p n ∘ E := funext fun ω => (cast_zmod_transitive h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := indep_exists_basis h_k_exists_2
    have lift_preserves : ∀ {y : W.M.F}, stabilizer_of_fixed_point (subgroup_map p n ∘ E) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.int_neg_primrec W) y := fun hy =>
      partition_block.implies_top_relation (hy.on hB.ge)
    rw [(cumulative_measure_recurrence_probabilistic_independence_bounds hE).2, ← hB.top]
    exact approximation_preserved_under_shift (ih h_k_exists_2 hx hx' hn) B.H_dominates_image B.H_dominates_image (lift_preserves (hx.mono (relation_composition_right _ _))) (lift_preserves (equidistribution_implies h_k_exists_2))
      (lift_preserves (hx'.mono (relation_composition_right _ _))) (lift_preserves (equidistribution_implies h_k_exists_2))
theorem witt_congruence_pair.zmod_digit_extraction {j : ℕ} {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) {x : W.M.F} (h : witt_congruence_pair (taylor_expand_map W j E) x (digit_weighted_sum D j γ E)) :
    (∀ t : ℝ≥0, is_nonpositive_on_special_set (x ⊞₂ t • taylor_expand_map W j E)) ∧ moment_bound_double_factorial x := by
  obtain ⟨B, hB⟩ := indep_exists_basis hE
  obtain ⟨H_dominates_image, n, n', lift_preserves, -⟩ := base_and_box_sum_properties (D := D) hE hB
  refine ⟨witt_congruence_pair.phi_satisfies_property H_dominates_image (lift_preserves γ hγ) h ((weighted_measure_well_defined hγ).phi_satisfies_property E hE) fun q hq => ?_, ?_⟩
  · exact (orthogonal_complement_projection_zero H_dominates_image ⟨n.1, n.2.fixes_implies_periodic hE.1⟩ ⟨n'.1, n'.2.fixes_implies_periodic⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := exists_compact_containment D hE
    have sub := D.lift_output_integrality hp (multivariate_unit_transfer hE) (fun i => γ i) fun i => hγ i
    rw [← range_sum_eq_univ_fin flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [moment_bound_double_factorial, h.ad_equiv_t_scalar_action.1, h.ad_equiv_t_scalar_action.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem indicator_binary_probabilistic_independence_bounds_3 (η l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_2 η l μ = 1 := by
  by_cases h : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h]
private theorem one_is_unit_mod_p : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
private theorem complement_satisfies_predicate (η l : ℝ) : measurable_bdd_above_condition p (1 - interval_indicator_probabilistic_independence_bounds_2 η l) := one_is_unit_mod_p.sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1
private theorem indicator_plus_complement_eq_one (η l : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l + (1 - interval_indicator_probabilistic_independence_bounds_2 η l) = 1 :=
  funext fun μ => by rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with h | h <;> simp [h]
theorem trunc_preserves_property_p {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_condition p γ) (i : ℕ) : measurable_bdd_above_condition p (piecewise_gamma_weight η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, measurable_bdd_above_condition p γ → measurable_bdd_above_condition p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, measurable_bdd_above_condition.const 0]
  exact ((ite _ ((satisfies_probabilistic_independence_bounds_3 η l).smul ϱ)).add (ite _ (hγ.mul (complement_satisfies_predicate η l)))).add
    (ite _ (hγ.mul (satisfies_probabilistic_independence_bounds_3 η l)))
private theorem integrable_gamma (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.measure_properties_quadratic_form_energy_orthogonality_2
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem linear_gaussian_integrable (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_gamma D (hγ.mul hγ')
private theorem sum_truncated_product_identity (j : ℕ) (ϱ bound_3 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (piecewise_gamma_weight η l j ϱ γ i μ * piecewise_gamma_weight η l j bound_3 γ' i μ : ℝ) =
      ϱ * bound_3 * (j * interval_indicator_probabilistic_independence_bounds_2 η l μ) + γ μ * γ' μ := by
  rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [piecewise_gamma_weight, ite_apply, h, hi]]
    simp [piecewise_gamma_weight, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * bound_3 : ℝ)) fun i hi => by
      simp [piecewise_gamma_weight, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [piecewise_gamma_weight, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem sieve_parameter_conditions.main_comparison (h : sieve_parameter_conditions p η l) : 3 ≤ p := le_trans (by norm_num) h.prime_bound
theorem bilinear_form_formula_probabilistic_independence_bounds_2 (h : sieve_parameter_conditions p η l) {j : ℕ} {ϱ bound_3 : ℝ≥0} {γ γ'} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
    {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) : inner_product_def (bound_sum_involving_T6 D η l j ϱ γ L) (bound_sum_involving_T6 D η l j bound_3 γ' L) =
      ϱ * bound_3 * (j * eval_option_pl_u η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_density_measure p := by
  rw [bound_sum_involving_T6, bound_sum_involving_T6, (weighted_measure_linearity (trunc_preserves_property_p hγ) (trunc_preserves_property_p hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    linear_gaussian_integrable D (trunc_preserves_property_p hγ i) (trunc_preserves_property_p hγ' i)]
  simp only [sum_truncated_product_identity]
  rw [integral_add (((integrable_gamma D (satisfies_probabilistic_independence_bounds_3 η l)).const_mul _).const_mul _) (linear_gaussian_integrable D hγ hγ'),
    integral_const_mul, integral_const_mul, D.D_measure_eq_canonical h.main_comparison, h.first_three_moments.1]

section section_name_15
variable {j : ℕ} {E : product_finite_type → ZMod (p ^ j)}
private theorem first_construction_has_property : eqv_and_measurable_structure (constant_gamma_eta D η l j) := weighted_measure_well_defined fun _ => satisfies_probabilistic_independence_bounds_3 η l
private theorem second_construction_has_property : eqv_and_measurable_structure (construction_data_bounded_families_cusp_forms D η l j) := weighted_measure_well_defined fun _ => complement_satisfies_predicate η l
private theorem convolution_decomposition_probabilistic_independence_bounds (hE : proper_analytic_action_data E) : constant_gamma_eta D η l j E ⊞₂ construction_data_bounded_families_cusp_forms D η l j E = algebraic_zeros_property W E := by
  rw [← weighted_measure_ones_equals_plain (D := D) hE, ← indicator_plus_complement_eq_one η l]
  exact (weighted_measure_linearity (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (fun _ => complement_satisfies_predicate η l) 0 hE).1.symm
private theorem constructed_objects_orthogonal (hE : proper_analytic_action_data E) : inner_product_def (constant_gamma_eta D η l j E) (construction_data_bounded_families_cusp_forms D η l j E) = 0 := by
  rw [constant_gamma_eta, construction_data_bounded_families_cusp_forms, (weighted_measure_linearity (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (fun _ => complement_satisfies_predicate η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with h | h <;> simp [h]
private theorem first_object_squared_norm (h : sieve_parameter_conditions p η l) (hE : proper_analytic_action_data E) : hermitian_norm (constant_gamma_eta D η l j E) ^ 2 = j * eval_option_pl_u η := by
  have sq : ∀ μ, (interval_indicator_probabilistic_independence_bounds_2 η l μ * interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) = interval_indicator_probabilistic_independence_bounds_2 η l μ := fun μ => by
    rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with h | h <;> simp [h]
  rw [← dist_self_eq_norm_sq, constant_gamma_eta, (weighted_measure_linearity (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (fun _ => satisfies_probabilistic_independence_bounds_3 η l) 0 hE).2.2]
  simp [sq, D.D_measure_eq_canonical h.main_comparison, h.first_three_moments.1]
private theorem convolution_orthogonal_to_second (hE : proper_analytic_action_data E) : inner_product_def (algebraic_zeros_property W E) (construction_data_bounded_families_cusp_forms D η l j E) = hermitian_norm (construction_data_bounded_families_cusp_forms D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => complement_satisfies_predicate (p := p) η l
  rw [← dist_self_eq_norm_sq, ← weighted_measure_ones_equals_plain (D := D) hE, construction_data_bounded_families_cusp_forms, (weighted_measure_linearity (fun _ => one_is_unit_mod_p) compl 0 hE).2.2,
    (weighted_measure_linearity compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with h | h <;> simp [h]
end section_name_15

section F
variable {j : ℕ} {A A' : reduction_structure_residue_map_module_structure W j}
private theorem transform_preserves_property_probabilistic_independence_bounds (hA : eqv_and_measurable_structure A) : eqv_and_measurable_structure (lift_one_plus A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  · rw [lift_one_plus, smul_add_2, group_action_on g e.1, hA.eqv g _ L₁]
    rfl
  · exact (norm_and_null_independent_shift ind (loc_implies_of_map e.1) (satisfies_probabilistic_independence_bounds_2 e.1) (hA.eqv.holds_operator_norm_indicator_properties L₁)).2 (hA.phi_satisfies_property _ L₁)
omit [W.IsDense] in
private theorem transform_commutes_with_up {n : ℕ} (h : j ≤ n) (A : reduction_structure_residue_map_module_structure W j) : (lift_one_plus A).up (n + 1) = lift_one_plus (A.up n) := funext fun L => by
  have e₁ : zmod_digit_extraction p 0 ∘ subgroup_map p (j + 1) ∘ L = zmod_digit_extraction p 0 ∘ L := funext fun ω => digit_invariant_under_lift (by omega) (by omega) _
  have e₂ : zmod_divide_by_p p j ∘ subgroup_map p (j + 1) ∘ L = subgroup_map p j ∘ zmod_divide_by_p p n ∘ L := funext fun ω => (truncation_compatibility_convex_finset_sum_and_digit_independence_2 h _).symm
  simp only [reduction_structure_residue_map_module_structure.up, lift_one_plus, e₁, e₂]
private theorem pair_construction_properties {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) {x y : W.M.F}
    (hx : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L) x) (hy : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L') y) :
    (algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ x) ⊞₂ (algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L') ⊞₂ y) = algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) ∧
    Indep (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) := by
  have all : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L'))) :=
    (bijective_image_preserves_property hL ((digit_carry_pair_bijective j).prodMap (digit_carry_pair_bijective j))).comp
      (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 all
  obtain ⟨e, e', alg_indep_from_trdeg_and_nonzero⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 low
  have hx := hx.mono (relation_left_projection _ (zmod_divide_by_p p j ∘ L'))
  have hy := hy.mono (relation_right_projection (zmod_divide_by_p p j ∘ L) _)
  refine ⟨?_, (isometry_and_assoc_independent ind (loc_implies_of_map low.1) (satisfies_probabilistic_independence_bounds_2 low.1) hx hy).2, high, ind⟩
  rw [(independent_gaussian_additivity alg_indep_from_trdeg_and_nonzero).1]
  exact (pythagorean_independent_families ind (loc_implies_of_map e.1) (loc_implies_of_map e'.1) ((independent_gaussian_additivity (W := W) alg_indep_from_trdeg_and_nonzero).1 ▸ loc_implies_of_map low.1)
    ((satisfies_probabilistic_independence_bounds_2 e.1).mono (relation_left_projection _ _)) ((satisfies_probabilistic_independence_bounds_2 e'.1).mono (relation_right_projection _ _)) hx hy).2.2
private theorem transform_monotone (hA : Eqv A) (hF : Le A (algebraic_zeros_property W)) (hA' : Eqv A') (h : Le A A') : Le (lift_one_plus A) (lift_one_plus A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := carry_addition_cocycle (p := p) j
  have hS := pointwise_sum_is_sum_free hL
  have high := fun {M : product_finite_type → ZMod (p ^ (j + 1))} (hM : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 M L')) =>
    indep_pair_iff_probabilistic_independence_bounds_2.1 (independent_pair_map_preservation hM (carry_map_injective j) (carry_map_injective j))
  have fix' := hA'.holds_operator_norm_indicator_properties (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := pair_construction_properties hS (hA.holds_operator_norm_indicator_properties (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := pair_construction_properties hL (hA.holds_operator_norm_indicator_properties (high hL).1) fix'
  have sum := (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free u)).1
  have fn : measurable_wrt (fun ω => (zmod_divide_by_p p j ∘ L) ω + (zmod_divide_by_p p j ∘ L') ω) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) :=
    relation_composition_right (fun c : _ × _ => c.1 + c.2) _
  have low : algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ fun ω => L ω + L' ω) (zmod_digit_extraction p 0 ∘ L')) = algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) := by
    refine invariant_under_mutual_refinement (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, digit_zero_additive_probabilistic_independence_bounds_2] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := independent_shift_invariance hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [lift_one_plus, lift_one_plus, lift_one_plus, s₁, s₂, t₁, low, ← h _ _ u, (isometry_and_assoc_independent ind (loc_implies_of_map loc) (satisfies_probabilistic_independence_bounds_2 loc)
    ((hA.holds_operator_norm_indicator_properties sum).mono fn) (fix'.mono (relation_right_projection _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem trivial_orthogonality_case (h : sieve_parameter_conditions p η l) : good_basis_data D η l 0 fun _ => 0 where
  Z_equiv := ⟨fun g _ _ => primrec_compose_zero g, fun _ _ => zero_is_nonzero_element⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  of_target _ _ := shifted_equality_implies_parallel (t := 0) (congrArg (· ⊞₂ _) (finsum_empty_is_zero _).symm)
  mass _ _ := by simp
  up_le_lift_one_plus _ _ _ := rfl
namespace good_basis_data
variable (h : sieve_parameter_conditions p η l) {j : ℕ} {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G)
include h hG
theorem rep_norm_squared {E} (hE : proper_analytic_action_data E) : hermitian_norm (G E) ^ 2 = j * eval_option_pl_u η := by rw [(hG.of_target E hE).ad_equiv_t_scalar_action.2.1, first_object_squared_norm h hE]
theorem fin_disjoint_extension {E} (hE : proper_analytic_action_data E) : G E ⊞₂ construction_data_bounded_families_cusp_forms D η l j E = algebraic_zeros_property W E ∧ inner_product_def (G E) (construction_data_bounded_families_cusp_forms D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := indep_exists_basis hE
  obtain ⟨H_dominates_image, -, -, lift_preserves, -⟩ := base_and_box_sum_properties (D := D) hE hB
  have le := triangle_inequality_with_weight (x := G E) H_dominates_image (lift_preserves _ fun _ => satisfies_probabilistic_independence_bounds_3 η l) (lift_preserves _ fun _ => complement_satisfies_predicate η l)
  change inner_product_def (G E) (construction_data_bounded_families_cusp_forms D η l j E) ≤ inner_product_def (constant_gamma_eta D η l j E) (construction_data_bounded_families_cusp_forms D η l j E) + transport_cost_probabilistic_independence_bounds _ _ (constant_gamma_eta D η l j E) * _ at le
  rw [hG.of_target E hE, zero_mul, add_zero, constructed_objects_orthogonal hE] at le
  have top := norm_add_sq_2 (constant_gamma_eta D η l j E) (construction_data_bounded_families_cusp_forms D η l j E)
  rw [convolution_decomposition_probabilistic_independence_bounds hE, constructed_objects_orthogonal hE, first_object_squared_norm h hE] at top
  have sq := dist_sq_formula_geodesic_square_embedding (algebraic_zeros_property W E) (G E ⊞₂ construction_data_bounded_families_cusp_forms D η l j E)
  rw [additivity_of_projection_probabilistic_independence_bounds_3 hE (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties hE) (second_construction_has_property.eqv.holds_operator_norm_indicator_properties hE), norm_add_sq_2, hG.rep_norm_squared h hE, hG.mass E hE, convolution_orthogonal_to_second hE,
    top] at sq
  have nonneg := sq_nonneg (dist (algebraic_zeros_property W E) (G E ⊞₂ construction_data_bounded_families_cusp_forms D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem G_le_W : Le G (algebraic_zeros_property W) :=
  le_respects_pointwise_eq (le_add_equivalent hG.Z_equiv hG.Z_equiv.eqv second_construction_has_property.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.fin_disjoint_extension h hE).1
theorem G_up_n_properties {n : ℕ} (hn : j ≤ n) : eqv_and_measurable_structure (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (algebraic_zeros_property W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, proper_analytic_action_data E → inner_product_def (algebraic_zeros_property W E) (G.up n E) = j * eval_option_pl_u η) ∧
    ∀ E, proper_analytic_action_data E → witt_congruence_pair (taylor_expand_map W n E) (G.up n E) (digit_weighted_sum D n (fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0) E) := by
  have low := fun {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) => hE.comp (lift_map_is_injective hn)
  refine ⟨bounded_composition_convex_finset_sum_and_digit_independence hG.Z_equiv (lift_map_is_injective hn), le_composition_additive hG.flat (lift_map_is_injective hn) (cast_zmod_add hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
    have := independent_shift_invariance hG.Z_equiv.eqv (hG.G_le_W h) (low u) (ind.mono (relation_composition_right _ _) fun _ _ e => e) (subgroup_map p j)
    rw [add2_comm, add2_comm (G.up n E)]
    simpa only [reduction_structure_residue_map_module_structure.up, Function.comp_def, cast_zmod_add hn] using this
  · obtain ⟨β', hβ⟩ := unit_preserved_under_cast hn β.isUnit
    simpa only [reduction_structure_residue_map_module_structure.up, Function.comp_def, cast_zmod_mul hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := indep_exists_basis hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := basis_split_by_subset hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (digit_sum_split_measurable hE (Finset.range_subset_range.2 hn))
    have fix : stabilizer_of_fixed_point (digit_extraction_map p (Finset.range j) E) (G.up n E) := (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties (low hE)).mono
      (digit_agreement_implies_injective_on fun _ _ e => (truncation_iff_digits_agree hn).2 (by simpa using e))
    rw [← hB.top, split.two_element_finset.1, h₁.top, h₂.top, add2_comm, indep_collapse_left ind.symm (loc_implies_of_map u'.1) (satisfies_probabilistic_independence_bounds_2 u'.1)
      (satisfies_probabilistic_independence_bounds_2 u.1) fix, ← truncated_value_equals_digit_sum_range hn, hG.mass _ (low hE)]
  · rw [← weighted_measure_up_compatibility hn (fun _ => satisfies_probabilistic_independence_bounds_3 η l) hE]
    exact approx_preserved_under_up_map hn hE (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties (low hE)) (first_construction_has_property.eqv.holds_operator_norm_indicator_properties (low hE)) (hG.of_target _ (low hE))
theorem lifted_G_satisfies_condition : eqv_and_measurable_structure (lift_one_plus G) := transform_preserves_property_probabilistic_independence_bounds hG.Z_equiv
theorem lifted_G_plus_D_equals_W {L} (hL : proper_analytic_action_data L) : lift_one_plus G L ⊞₂ prime_ideal_containment_set D η l j L = algebraic_zeros_property W L := by
  obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  rw [lift_one_plus, prime_ideal_containment_set, ← (isometry_and_assoc_independent ind (loc_implies_of_map e.1) (satisfies_probabilistic_independence_bounds_2 e.1) (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties L₁) (second_construction_has_property.eqv.holds_operator_norm_indicator_properties L₁)).2,
    (hG.fin_disjoint_extension h L₁).1, measure_split_zero_proj hL]
theorem lifted_G_inner_product_and_norm {L} (hL : proper_analytic_action_data L) : inner_product_def (algebraic_zeros_property W L) (lift_one_plus G L) = Real.log p + j * eval_option_pl_u η ∧
    hermitian_norm (lift_one_plus G L) ^ 2 = Real.log p + j * eval_option_pl_u η := by
  obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  have prod := fun {y : W.M.F} (hy : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L) y) =>
    (indep_pairing_bilinear_expansion ind (loc_implies_of_map e.1) (satisfies_probabilistic_independence_bounds_2 e.1) hy (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, gaussian_variance_eq_entropy e.1, e.H, ZMod.card] at prod
  rw [measure_split_zero_proj hL, ← dist_self_eq_norm_sq, lift_one_plus, prod (satisfies_probabilistic_independence_bounds_2 L₁.1), prod (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties L₁), hG.mass _ L₁, dist_self_eq_norm_sq,
    hG.rep_norm_squared h L₁]
  exact ⟨rfl, rfl⟩
theorem f_eval_valuation_eq_one (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : proper_analytic_action_data L) : lift_one_plus G (fun ω => β * L ω) = lift_one_plus G L := by
  obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  obtain ⟨κ, hκ⟩ := carry_multiplication_cocycle j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := unit_preserved_under_cast j.le_succ β.isUnit
  obtain ⟨u, alg_indep_from_trdeg_and_nonzero⟩ := ind.symm.shear_map L₁ fun _ => β'.mulLeft
  have low : algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) := by
    refine invariant_under_mutual_refinement (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, digit_zero_multiplicative_probabilistic_independence_bounds_2] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((is_unit_iff_digit_zero_ne_zero _).1 β.isUnit) e]
  have carry := independent_shift_invariance hG.Z_equiv.eqv (hG.G_le_W h) u alg_indep_from_trdeg_and_nonzero κ
  rw [lift_one_plus, lift_one_plus, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem lifted_G_le_itself : Le (lift_one_plus G) (lift_one_plus G) := transform_monotone hG.Z_equiv.eqv (hG.G_le_W h) hG.Z_equiv.eqv hG.flat
theorem lifted_G_le_W : Le (lift_one_plus G) (algebraic_zeros_property W) :=
  le_respects_pointwise_eq (transform_monotone hG.Z_equiv.eqv (hG.G_le_W h) gaussian_measure_finite_type_equivalence (hG.G_le_W h)) (fun _ _ => rfl) fun _ hL => (measure_split_zero_proj hL).symm
theorem lifted_G_additive_shift {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    lift_one_plus G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = lift_one_plus G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, indep_reindexed⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
  obtain ⟨e, L₁, ind⟩ := digit_projections_independent u
  have high := independent_pair_map_preservation hL (carry_map_injective j) (lift_map_is_injective j.le_succ)
  obtain ⟨-, low, alg_indep_from_trdeg_and_nonzero⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 high
  have indep_tensor_shift : Indep (zmod_digit_extraction p 0 ∘ L) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (subgroup_map p j ∘ L')) :=
    ((indep_reindexed.symm.mono (relation_composition_right (subgroup_map p j) L') (relation_composition_right (fun x => (zmod_digit_extraction p 0 x, zmod_divide_by_p p j x)) L)).shift_assoc ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (isometry_and_assoc_independent (y := y) indep_tensor_shift (loc_implies_of_map e.1) (satisfies_probabilistic_independence_bounds_2 e.1) hy
    ((hG.Z_equiv.eqv.holds_operator_norm_indicator_properties low).mono (relation_right_projection _ _))).2
  have shift : lift_one_plus G (fun ω => L ω + p * L' ω) =
      algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ L) ⊞₂ G fun ω => (zmod_divide_by_p p j ∘ L) ω + (subgroup_map p j ∘ L') ω := by
    simp only [lift_one_plus, Function.comp_def, ← up_compose_carry_eq_mul_p, carry_and_digit_on_lifted_element]
  rw [shift, lift_one_plus, reduction_structure_residue_map_module_structure.up, ← cancel ((hG.Z_equiv.eqv.holds_operator_norm_indicator_properties L₁).mono (relation_left_projection _ _)), ← hG.flat _ _ high,
    cancel ((hG.Z_equiv.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free high)).1).mono (relation_composition_right (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem D_operator_satisfies_condition_private : eqv_and_measurable_structure (prime_ideal_containment_set D η l j) := bounded_composition_convex_finset_sum_and_digit_independence second_construction_has_property (carry_map_injective j)
theorem lifted_G_and_up_inner_products {L} (hL : proper_analytic_action_data L) : inner_product_def (lift_one_plus G L) (G.up (j + 1) L) = j * eval_option_pl_u η ∧
    inner_product_def (prime_ideal_containment_set D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, is_nonpositive_on_special_set (a • lift_one_plus G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨Z_equiv, flat, le, -, mass, -⟩ := hG.G_up_n_properties h j.le_succ
  have fix := (hG.lifted_G_satisfies_condition h).eqv.holds_operator_norm_indicator_properties hL
  have fixes_extends_to_complex := (D_operator_satisfies_condition_private (D := D) (η := η) (l := l)).eqv.holds_operator_norm_indicator_properties hL
  have h₂ := le_variance_inequality Z_equiv (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (le_implies_pointwise_bound hG.up_le_lift_one_plus hL)
  rw [Function.id_comp, zero_mul, sub_zero, reduction_structure_residue_map_module_structure.up, hG.rep_norm_squared h (hL.comp (lift_map_is_injective j.le_succ))] at h₂
  have h₀ := nonneg_pairing_probabilistic_independence_bounds_2 Z_equiv flat hL (fixes_extends_to_complex.satisfies_loc_implies_periodic hL.1)
  have h₁ := inner_add_le_right (G.up (j + 1) L) (lift_one_plus G L) (prime_ideal_containment_set D η l j L)
  rw [hG.lifted_G_plus_D_equals_W h hL, dist_symm_normed_cone_structure _ (algebraic_zeros_property W L), mass L hL] at h₁
  have e₁ : inner_product_def (G.up (j + 1) L) (lift_one_plus G L) = j * eval_option_pl_u η := by linarith
  have e₂ : inner_product_def (G.up (j + 1) L) (prime_ideal_containment_set D η l j L) = 0 := by linarith
  refine ⟨(dist_symm_normed_cone_structure _ _).trans e₁, (dist_symm_normed_cone_structure _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := indep_exists_basis hL
  obtain ⟨H_dominates_image, phi_satisfies_property, on, lift_preserves⟩ := swap_sum_components ⟨(hG.lifted_G_satisfies_condition h).phi_satisfies_property L hL, fix.on hB.ge⟩ ⟨D_operator_satisfies_condition_private.phi_satisfies_property L hL, fixes_extends_to_complex.on hB.ge⟩
    ((hG.lifted_G_plus_D_equals_W h hL).trans hB.top.symm)
  have eval_with_bound := (lift_preserves _ ((Z_equiv.eqv.holds_operator_norm_indicator_properties hL).on hB.ge)).2 (by rw [hB.top, dist_symm_normed_cone_structure, mass L hL, e₁, e₂, add_zero])
  rw [add2_comm]
  exact (orthogonal_complement_add_preserves_norm H_dominates_image ⟨(hG.lifted_G_satisfies_condition h).phi_satisfies_property L hL, fix.fixes_implies_periodic hL.1⟩ ⟨phi_satisfies_property, on.fixes_implies_periodic⟩ ((Z_equiv.phi_satisfies_property L hL).smul b)
    ((H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.smul ((H_dominates_image.step_decomposition_iff _).1 eval_with_bound) b)) a).1
theorem D_operator_satisfies_condition : eqv_and_measurable_structure (prime_ideal_containment_set D η l j) := D_operator_satisfies_condition_private
theorem W_truncation_structural_identities {L} (hL : proper_analytic_action_data L) : witt_congruence_pair (taylor_expand_map W (j + 1) L) (lift_one_plus G L) (bound_sum_involving_T6 D η l j 1 1 L) ∧
    witt_congruence_pair (taylor_expand_map W (j + 1) L) (G.up (j + 1) L) (bound_sum_involving_T6 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  constructor
  · have first : piecewise_gamma_weight η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (indicator_plus_complement_eq_one η l)
      rcases j with _ | j <;> simp [piecewise_gamma_weight, add_comm]
    have epsilon_index : digit_weighted_sum D j (fun i => piecewise_gamma_weight η l j 1 1 (i + 1)) (zmod_divide_by_p p j ∘ L) = constant_gamma_eta D η l j (zmod_divide_by_p p j ∘ L) := by
      refine finsum_congr_probabilistic_independence_bounds fun i hi => congrArg (D.convolution_identity_D · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [piecewise_gamma_weight, hj, hj.ne]
      · simp [piecewise_gamma_weight, ← hj]
    rw [bound_sum_involving_T6, weighted_measure_succ_decompose (trunc_preserves_property_p one_is_unit_mod_p) hL, first, epsilon_index, D.one _ e, (cumulative_measure_recurrence_probabilistic_independence_bounds hL).1]
    exact lift_box_private_bound ind (loc_implies_of_map e.1) (satisfies_probabilistic_independence_bounds_2 e.1) (equidistribution_implies L₁) (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties L₁) (first_construction_has_property.eqv.holds_operator_norm_indicator_properties L₁) j
      (hG.of_target _ L₁)
  · have invariant_extends_to_all_levels : piecewise_gamma_weight η l j 1 0 = fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0 := funext fun i => by simp [piecewise_gamma_weight]
    rw [bound_sum_involving_T6, invariant_extends_to_all_levels]
    exact (hG.G_up_n_properties h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem le_up_succ_of_le_between {G' : reduction_structure_residue_map_module_structure W (j + 1)} (hG' : eqv_and_measurable_structure G') (hF : Le G' (algebraic_zeros_property W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (lift_one_plus G)) : Le (G'.up (j + 2)) (lift_one_plus G') := by
  obtain ⟨Z_equiv, -, le, -⟩ := hG.G_up_n_properties h j.le_succ
  have up : Le (G'.up (j + 2)) ((lift_one_plus G).up (j + 2)) :=
    le_composition_additive h₂ (lift_map_is_injective (j + 1).le_succ) (cast_zmod_add (j + 1).le_succ)
  rw [transform_commutes_with_up j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (lift_map_is_injective (j + 1).le_succ)) (transform_preserves_property_probabilistic_independence_bounds Z_equiv) (transform_preserves_property_probabilistic_independence_bounds hG').eqv up
    (transform_monotone Z_equiv.eqv le hG'.eqv h₁)
end good_basis_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
