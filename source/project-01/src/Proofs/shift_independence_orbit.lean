module

public import Proofs.mapped_finset_dependence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j d : ℕ}

namespace conditional_lift_independence
theorem shift_injective_across_levels (q l l' : ℕ) : valuation_subring_not_mem_iff q (even_embedding l) ≠ valuation_subring_not_mem_iff q (odd_embedding l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem shift_not_in_orbit {q : ℕ} (l : ℕ) : valuation_subring_not_mem_iff q (odd_embedding l) ∉ variable_set_upto_n q even_embedding d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  shift_injective_across_levels q l' l e
omit [Fact p.Prime] in
theorem sigma_action_on_shifted_element {σ : equiv_relabeling_as_monodromy_matrix} (hσ : shift_operator_data p j d σ) {a : localization_at_prime_derivation_existence_localization p j} (ha : a.support ⊆ Finset.range d) :
    loc_rename σ (lift_to_zmod_p_pow a) = (fun ω => lift_to_zmod_p_pow a ω + eval_2 _ odd_embedding a ω) ∧ loc_rename σ (eval_2 _ odd_embedding a) = eval_2 _ odd_embedding a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem indep_of_construction {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) (prime_homogeneity_conjecture (mapped_finset_image (p ^ (j + 1)) even_embedding t)) :=
  indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_mapped_support even_embedding (s := {a}) Finsupp.support_single_subset) (reindex_depends_on _)
    (disjointness_preserved_under_image (by simpa using ha))
theorem finsupp_indicator_exists (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G) {g : transfer_structure_congruence p j}
omit h hG in
theorem invariant_element_membership {β : ℕ →₀ ℝ} {u : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding d) u)
    (hσ : ∀ σ, shift_operator_data p j d σ → σ • (u ⊞₂ V_sum W odd_embedding g β) = u ⊞₂ V_sum W odd_embedding g β) : approximation_condition_probabilistic_independence_bounds d g β u :=
  ⟨⟨_, hu, shift_not_in_orbit⟩, hu.lift_preserves, hσ⟩
include h hG
theorem single_finsupp_bound (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    approximation_condition_probabilistic_independence_bounds d g (Finsupp.single i 1) (scaled_y0 G c (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) ∧
      inner_product_def (mf_truncation G d) (scaled_y0 G c (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) = inner_product_def (mf_truncation G d) (V_sum W even_embedding g (Finsupp.single i 1)) := by
  have theta : ∀ ι, V_sum W ι g (Finsupp.single i 1) = algebraic_zeros_property W (eval_2 _ ι (adjugate_matrix_from_b g i)) := fun ι => by
    rw [indicator_decomposition_independent_family_triangular_decomposition ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], independent_family_singleton]
  have u := ghost_component_is_unit_or_zero g i
  have u' := satisfies_eqv odd_embedding g i
  have dep := fun ι => eval_depends_on_finite_vars ι (hg.2 i hi)
  refine ⟨invariant_element_membership ((satisfies_and h hG u).2.atom_in_empty_support (dep even_embedding)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (lift_to_zmod_p_pow (adjugate_matrix_from_b g i)) (eval_2 _ odd_embedding (adjugate_matrix_from_b g i)) := indep_of_disjoint_supports_probabilistic_independence_bounds (dep even_embedding) (dep odd_embedding)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact shift_not_in_orbit l')
    rw [theta, smul_add_2, (is_independent_family_triangular_decomposition h hG).eqv σ _ u, group_action_on σ u'.1, (sigma_action_on_shifted_element hσ (hg.2 i hi)).1,
      (sigma_action_on_shifted_element hσ (hg.2 i hi)).2]
    exact le_independent_family_triangular_decomposition h hG _ _ (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨u, u', ind⟩)
  · have prod := fun y => pi_conjugate_pair_update_bilinear (Z := fun i => lift_to_zmod_p_pow (adjugate_matrix_from_b g i)) (finite_product_ghost_components g (Finset.range d))
      (fun i _ => satisfies_and (c := i ∈ (∅ : Finset ℕ)) h hG (ghost_component_is_unit_or_zero g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, eq_empty_x h hG hg, ghost_map_product_decomposition, (prod _ (of_pair h hG u)).1, (prod _ (of_eqv_and_membership u (satisfies_and h hG u))).1,
      cross_vanishes h hG u, of_and_formula h hG u]
    simp
theorem general_finsupp_properties (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : approximation_condition_probabilistic_independence_bounds d g β (box_finset_sum s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) ∧
      inner_product_def (mf_truncation G d) (box_finset_sum s fun i => scaled_y0 G (c i) (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) = inner_product_def (mf_truncation G d) (V_sum W even_embedding g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [indicator_decomposition_independent_family_triangular_decomposition even_embedding g hβ, finsum_empty_is_zero, finsum_empty_is_zero]
    refine ⟨invariant_element_membership (indexed_set_nonempty_closed _).1.zero fun σ _ => ?_, rfl⟩
    rw [indicator_decomposition_independent_family_triangular_decomposition odd_embedding g hβ, finsum_empty_is_zero, infop_zero_right, primrec_compose_zero]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := finsupp_indicator_exists s
    have hs' := (Finset.subset_insert a s).trans hs
    have matrix_det_norm_lower_bound := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := single_finsupp_bound h hG hg (Finset.mem_range.1 matrix_det_norm_lower_bound) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := additive_compatibility h hG hg (Finsupp.support_single_subset.trans (by simpa using matrix_det_norm_lower_bound)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(of_g_and_s h hG g _ c).good_set_insert ha, e]
    exact ⟨this.1, this.2.1⟩
theorem eval_eq_weighted_sum_extended_dim {indexing_structure : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    approximation_condition_probabilistic_independence_bounds d' g β (choose_good_lift G indexing_structure d) ∧ inner_product_def (mf_truncation G d') (choose_good_lift G indexing_structure d) = inner_product_def (mf_truncation G d') (V_sum W even_embedding g β) := by
  obtain ⟨k, s, ha⟩ := exists_generator_2 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, V_sum W ι g β = V_sum W ι k β := fun ι => by
    rw [indicator_decomposition_independent_family_triangular_decomposition ι g hβ', indicator_decomposition_independent_family_triangular_decomposition ι k hβ', ← of_range_decomposition ι hg, ← of_range_decomposition ι ha.1]
  rw [equals_probabilistic_independence_bounds_2 h hG ha, approximation_condition_probabilistic_independence_bounds, theta, theta]
  exact general_finsupp_properties h hG (triangular_degree_monotone ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G)
  {indexing_structure h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)}
include h hG
theorem eval_eq_weighted_sum_at_dim (hB : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    approximation_condition_probabilistic_independence_bounds d g β (choose_good_lift G indexing_structure d) ∧ inner_product_def (mf_truncation G d) (choose_good_lift G indexing_structure d) = inner_product_def (mf_truncation G d) (V_sum W even_embedding g β) :=
  eval_eq_weighted_sum_extended_dim h hG hB hg hβ le_rfl
theorem weight_function_additive_on_join (hB : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) (hB' : h_cartan_matrix ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) :
    inner_product_def (mf_truncation G d) (choose_good_lift G indexing_structure d ⊞₂ choose_good_lift G h_cartan_matrix d) = inner_product_def (mf_truncation G d) (choose_good_lift G indexing_structure d) + inner_product_def (mf_truncation G d) (choose_good_lift G h_cartan_matrix d) := by
  obtain ⟨β, supp, hβ⟩ := finsupp_indicator_exists (Finset.range d)
  obtain ⟨p₁, i₁⟩ := eval_eq_weighted_sum_at_dim h hG hB (identity_is_triangular d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := eval_eq_weighted_sum_at_dim h hG hB' (identity_is_triangular d) β (by simpa using hβ)
  exact (additive_compatibility h hG (identity_is_triangular d) supp supp p₁ p₂ i₁ i₂).2.2

theorem weight_function_monomial_basis_property {d₀ : ℕ} (hB : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d₀) : good_sequence_properties (mf_truncation G) (choose_good_lift G indexing_structure) := by
  refine eventually_constant_vanishing (y := choose_good_lift G indexing_structure d₀) (y' := mf_truncation G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (p_adic_ball_monotone hd)
    have mem := satisfies_and (c := False) h hG (ghost_component_is_unit_or_zero 1 d)
    rw [conditional_lift_false_case G not_false] at mem
    have zero : ∀ y : W.M.F, stabilizer_of_fixed_point (prime_homogeneity_conjecture (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) y → inner_product_def (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d))) y = 0 :=
      fun y => inner_prod_independent_families (indep_of_construction Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (properties_triple h hG hd').2.1
    have f₂ := (properties_triple h hG (bot_le (a := adjoint_pair_cyclic_intertwiner_eigenvector p d))).2.1
    rw [← ih, ← bot_eq_x h hG, ← bot_eq_x h hG, succ_decomposition_probabilistic_independence_bounds h hG hd', succ_decomposition_probabilistic_independence_bounds h hG bot_le]
    refine difference_measure_translation_invariance _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((config_range_nonempty_closed _).1.box _ f₁ _ f₂), add_zero]
theorem erased_index_family_has_property (g : transfer_structure_congruence p j) (i : ℕ) : good_sequence_properties (mf_truncation G) fun d => mf_from_group_finset G g ((Finset.range d).erase i) := by
  refine eventually_constant_vanishing (y := 0) (y' := G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) ?_
  filter_upwards [eventually_stabilizing_equiv.stabilized_up_to_eventually g, eventually_gt_atTop i] with d hg hi
  rw [eq_empty_x h hG hg, ghost_map_product_decomposition, (of_g_and_s h hG g _ _).erase (Finset.mem_range.2 hi),
    ← difference_measure_translation_invariance (mf_from_group_finset G g ((Finset.range d).erase i)) 0 _ (by simp), midpoint_zero_left]
  rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds
