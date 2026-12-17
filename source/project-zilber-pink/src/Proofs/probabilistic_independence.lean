module

public import Proofs.independent_family_support

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (good_sequence_properties eventually_constant_implies_membership indexed_fixed_set_nonempty_closed eval_depends_on_finite_support dist_invariant_under_unit_translation)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (finsum_empty_is_zero finprod_singleton)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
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
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j d : ℕ}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
theorem distinct_shifted_values (q l l' : ℕ) : trace_JAJA q (even_embedding l) ≠ trace_JAJA q (odd_embedding l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem value_not_in_set {q : ℕ} (l : ℕ) : trace_JAJA q (odd_embedding l) ∉ character_set_range q even_embedding d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact distinct_shifted_values q m l e
omit [Fact p.Prime] in
theorem action_on_supported_element {σ : equiv_relabeling_as_monodromy_matrix} (hσ : algebra_map_weight_structure p j d σ) {a : localization_at_prime_derivation_existence_localization p j} (ha : a.support ⊆ Finset.range d) :
    loc_action σ (lift_to_zmod_p_pow a) = (fun ω => lift_to_zmod_p_pow a ω + four_point_cayley_matrix _ odd_embedding a ω) ∧ loc_action σ (four_point_cayley_matrix _ odd_embedding a) = four_point_cayley_matrix _ odd_embedding a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [loc_action, four_point_cayley_matrix, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem indep_construction_elements {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (j + 1)) even_embedding t)) := by
  exact indep_of_disjoint_index_sets (depends_on_support_subset even_embedding Finsupp.support_single_subset) (depends_on_projection _)
    (disjoint_image_under_shift (Finset.disjoint_singleton_left.2 ha))
theorem indicator_finsupp_existence (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {g : transfer_structure_congruence p j}
omit h hG in
theorem invariant_implies {β : ℕ →₀ ℝ} {u : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding d) u)
    (hσ : ∀ σ, algebra_map_weight_structure p j d σ → σ • (u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) = u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) :
    invariant_module_element d g β u := by
  exact ⟨⟨_, hu, fun l => value_not_in_set l⟩, hu.transitive_via, hσ⟩
include h hG
theorem single_index_property (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    invariant_module_element d g (Finsupp.single i 1) (scaled_y0 G c (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ∧
      fin_sum_inclusion (mf_truncation G d) (scaled_y0 G c (lift_to_zmod_p_pow (apply_group_element_at_index g i))) = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := support_condition_holds_for_shifted even_embedding g i
  have coefficient_true_branch (ι : ℕ ↪ ℕ) : mf_from_embedding_finsupp W ι g (.single i 1) = gamma_condition W (four_point_cayley_matrix _ ι (apply_group_element_at_index g i)) := by
    rw [eval_finsupp_indicator_decomposition ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      conditional_lift_independence.finprod_singleton]
  have e (y) (hy : pair_integral_fixed (lift_to_zmod_p_pow (apply_group_element_at_index g i)) (scaled_y0 G (i ∈ (∅ : Finset ℕ)) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) y) :
      fin_sum_inclusion (mf_truncation G d) y = fin_sum_inclusion (scaled_y0 G (i ∈ (∅ : Finset ℕ)) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) y := by
    rw [equals_under_condition h hG hg, product_expansion_via_conditional_lift]
    exact (product_map_single_coord_update (Z := fun l => lift_to_zmod_p_pow (apply_group_element_at_index g l)) (independence_of_family_from_finset g _)
      (fun l _ => properties_conjunction (c := l ∈ (∅ : Finset ℕ)) h hG (support_condition_holds_for_shifted even_embedding g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨invariant_implies ((properties_conjunction h hG hL).2.indep_implies_determined (eval_depends_on_finite_support even_embedding sup)) fun σ hσ => ?_, ?_⟩
  · have := action_on_supported_element hσ sup
    rw [coefficient_true_branch, smul_add_distributive, (satisfies_property_independent_family_triangular_decomposition (c := c) h hG).eqv σ _ hL, W_equivariance σ (support_condition_holds_for_shifted odd_embedding g i).1, this.1,
      this.2]
    exact le_W_x h hG _ _ (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hL, support_condition_holds_for_shifted odd_embedding g i, indep_of_disjoint_index_sets
      (eval_depends_on_finite_support even_embedding sup) (eval_depends_on_finite_support odd_embedding sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ value_not_in_set l)⟩)
  · rw [coefficient_true_branch, e _ (pairwise_relation_under_independent_L h hG hL), e _ (independent_family_membership hL (properties_conjunction h hG hL))]
    simp [pairing_formula_two_elements h hG hL, pairing_formula_element_and_full h hG hL]
theorem subset_indicator_property (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    invariant_module_element d g β (span_of_finset_pairwise s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ∧
      fin_sum_inclusion (mf_truncation G d) (span_of_finset_pairwise s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : mf_from_embedding_finsupp W ι g 0 = 0 := conditional_lift_independence.finsum_empty_is_zero _
    rw [Finset.sum_empty, conditional_lift_independence.finsum_empty_is_zero, t0]
    exact ⟨invariant_implies (indexed_fixed_set_nonempty_closed _).1.zero fun σ _ => by rw [t0, midpoint_zero_left, smul_zero_eq_zero_indexed_family_kernel_3], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := single_index_property h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (of_composition_independent_family_triangular_decomposition h hG g _ c).finprod_insert ha]
    exact (additivity_of_energy_optimal_lifts h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem submodule_extension_property {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    invariant_module_element d' g β (select_good_mf G cartan_matrix_condition d) ∧ fin_sum_inclusion (mf_truncation G d') (select_good_mf G cartan_matrix_condition d) = fin_sum_inclusion (mf_truncation G d') (mf_from_embedding_finsupp W even_embedding g β) := by
  obtain ⟨g', s, ha⟩ := good_map_exists (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have coefficient_true_branch (ι) : mf_from_embedding_finsupp W ι g' β = mf_from_embedding_finsupp W ι g β := by
    rw [eval_finsupp_indicator_decomposition ι g' hβ', eval_finsupp_indicator_decomposition ι g hβ', ← closure_of_range_decomposition ι ha.1, ← closure_of_range_decomposition ι hg]
  obtain ⟨hp, e⟩ := subset_indicator_property h hG (divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [equals_probabilistic_independence_bounds_3 h hG ha, product_expansion_via_conditional_lift]
  refine ⟨?_, e.trans (by rw [coefficient_true_branch])⟩
  unfold invariant_module_element at hp ⊢
  rwa [← coefficient_true_branch]
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)}
include h hG
theorem submodule_base_property (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    invariant_module_element d g β (select_good_mf G cartan_matrix_condition d) ∧ fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d) = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) := by
  exact submodule_extension_property h hG hB hg hβ le_rfl
theorem measure_additivity_submodules (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d ⊞₂ select_good_mf G h_cartan_matrix d) = fin_sum_inclusion (mf_truncation G d) (select_good_mf G cartan_matrix_condition d) + fin_sum_inclusion (mf_truncation G d) (select_good_mf G h_cartan_matrix d) := by
  obtain ⟨β, hs, hβ⟩ := indicator_finsupp_existence (Finset.range d)
  have u (B) (hB : B ≤ local_data_structure_p_adic_valuation_galois_2 p d) := submodule_base_property h hG hB (is_rational_identity d) β fun i => by simpa using hβ i
  exact (additivity_of_energy_optimal_lifts h hG (is_rational_identity d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem monotone_submodule_construction {d₀ : ℕ} (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) : good_sequence_properties (mf_truncation G) (select_good_mf G cartan_matrix_condition) := by
  refine eventually_constant_implies_membership (y := select_good_mf G cartan_matrix_condition d₀) (y' := mf_truncation G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have h_l1_norm_height := hB.trans (trunc_monotone hd)
    have hw := properties_conjunction (c := False) (L := lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) h hG (nonzero_implies_independent (by simp [coeff_of_single]))
    rw [conditional_lift_false_eq_up G not_false] at hw
    have triple_y_one_one_y_inv := (independence_support_nonneg h hG h_l1_norm_height).2.1
    have finite_step_range := (independence_support_nonneg h hG (bot_le (a := local_data_structure_p_adic_valuation_galois_2 p d))).2.1
    rw [recursive_step_probabilistic_independence_bounds h hG h_l1_norm_height, ← bottom_equals h hG, recursive_step_probabilistic_independence_bounds h hG bot_le, dist_invariant_under_unit_translation _ _ _ (by
      rw [inner_indep_families_zero (indep_construction_elements (by simp)) hw.1 hw.2 triple_y_one_one_y_inv, inner_indep_families_zero (indep_construction_elements (by simp)) hw.1 hw.2 finite_step_range,
        inner_indep_families_zero (indep_construction_elements (by simp)) hw.1 hw.2 ((fixed_set_of_cocycle_nonempty_closed _).1.box _ triple_y_one_one_y_inv _ finite_step_range), add_zero]),
      bottom_equals h hG, ih]
theorem erase_index_monotonicity (g : transfer_structure_congruence p j) (i : ℕ) : good_sequence_properties (mf_truncation G) fun d => lift_to_module_element G g ((Finset.range d).erase i) := by
  apply eventually_constant_implies_membership
  filter_upwards [eventually_coincides_with_range_span h hG g, eventually_gt_atTop i] with d hd hi
  have fl : independent_family_independent_family_triangular_decomposition (Finset.range d) fun l => G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g l)) :=
    of_composition_independent_family_triangular_decomposition h hG g _ fun _ => False
  rw [hd.2, lift_to_module_element, lift_to_module_element, fl.erase (Finset.mem_range.2 hi)]
  simpa using dist_invariant_under_unit_translation _ 0 _ (by simp)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
