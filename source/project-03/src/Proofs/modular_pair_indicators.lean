module

public import Proofs.modular_pair_constructions_3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

abbrev pair_zmod_lift (p j a b : ℕ) : product_finite_type → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := computable_pair_computable_function_closure_5_2 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)
def digit_pair_map (p j a b : ℕ) [Fact p.Prime] : product_finite_type → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (digit_extraction_map p (j + 1)) (digit_extraction_map p (j + 1)) ∘ pair_zmod_lift p j a b
def zmod_pair_indicator (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j m m' : ℕ) : W.M.F :=
  combined_shift_definition W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m') (pair_zmod_lift p j 0 1) (pair_zmod_lift p j m m')
def digit_pair_indicator (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j m m' : ℕ) : W.M.F :=
  combined_shift_definition W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m') (digit_pair_map p j 0 1) (digit_pair_map p j m m')
def shifted_indicator_add (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • zmod_pair_indicator W j (2 * i + 2) (2 * i + 3)
def binary_split_indicator (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : W.M.F := taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j 0) ⊞₂ taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j 1)

theorem distinct_pair_separated {a b : ℕ} (h : a ≠ b) : span_relation_weighted_sum_generators (pair_index_finset p j a b) (digit_pair_map p j a b) :=
  (pair_relation_modular_pair_constructions h).support_preserved_under_bijective_map ((digit_extraction_map p (j + 1)).prodCongr (digit_extraction_map p (j + 1))).bijective
theorem decomposition_modular_pair_constructions_3 (D : dense_data_structure W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : rel_prod_x (multi_convolution_from_vector D γ) (multi_convolution_from_vector D γ') (digit_pair_map p j a b) =
    digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j a) ⊞₂ digit_weighted_sum D (j + 1) γ' (modular_function_lifted_from_index p j b) := by
  rw [rel_prod_x, multi_convolution_from_vector, multi_convolution_from_vector]
  congr 2 <;> exact funext fun ω => (digit_extraction_map p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem subset_residue {a b d : ℕ} (ha : a < d) (hb : b < d) : pair_index_finset p j a b ⊆ variable_set_upto_n (p ^ (j + 1)) even_embedding d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem pointwise_sum_is_sum_free {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 e e')) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have sh := Indep.eval_succ_poly u i fun z => Equiv.addRight z
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ h_dense_subspace : W.M.F}
theorem dense_subspace_structure.distinct_pair_in_family (R : dense_subspace_structure W j d Ξ h_dense_subspace) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (kernel_quotient_path_construction W (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b))) := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  have u := (indep_pair_iff_probabilistic_independence_bounds_2.1 (linear_comb_preserves_independence_modular_pair_constructions one_ne_zero 1 (pair_relation_modular_pair_constructions (p := p) (j := j) hab).pair_AD_satisfies)).1
  rw [← weighted_measure_ones_equals_plain (D := D) u]
  refine R.zmod_digit_extraction D _ (fun _ => measurable_bdd_above_condition.const 1) _ u fun i hi ω ω' e => ?_
  rw [linear_comb_coeff_linearity _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem dense_subspace_structure.shifted_vector_is_feasible (R : dense_subspace_structure W j d Ξ h_dense_subspace) (D : dense_data_structure W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) {a : ℕ}
    (ha : a < d) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j a)) :=
  R.zmod_digit_extraction D γ hγ _ (singleton_relation a).pair_AD_satisfies fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem dense_subspace_structure.sum_of_shifted_vectors_satisfies_pairwise_condition (R : dense_subspace_structure W j d Ξ h_dense_subspace) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    witt_congruence_pair Ξ (kernel_quotient_path_construction W fun ω => modular_function_lifted_from_index p j a ω + modular_function_lifted_from_index p j b ω) (kernel_quotient_path_construction W (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b))) := by
  have g := pair_relation_modular_pair_constructions (p := p) (j := j) hab
  have on : ∀ {Z : product_finite_type → ZMod (p ^ (j + 1))}, measurable_wrt Z (pair_zmod_lift p j a b) → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j a b) (kernel_quotient_path_construction W Z) := fun f =>
    g.atom_in_empty_support ((satisfies_probabilistic_independence_bounds_2 (g.pair_AD_satisfies.1.pair_is_dependent f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (relation_composition_right (pair_zmod_lift p j a b) fun x => x.1 + x.2))
    (on (relation_composition_right (pair_zmod_lift p j a b) fun x => (digit_extraction_map p _).symm (1 • digit_extraction_map p _ x.1 + 1 • digit_extraction_map p _ x.2)))).trans
    (additive_relation_special_case hp g.pair_AD_satisfies)

theorem dense_subspace_structure.perturbed_pair_preserves_feasibility_and_relation (R : dense_subspace_structure W j d Ξ h_dense_subspace) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) u) (hb : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) b) (index_degree : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace b)
    (of_target : witt_congruence_pair (binary_split_indicator W j) u b) (θ : ℝ≥0) :
    witt_congruence_pair Ξ (u ⊞₂ θ • zmod_pair_indicator W j m m') (b ⊞₂ θ • digit_pair_indicator W j m m') ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (b ⊞₂ θ • digit_pair_indicator W j m m') := by
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  have g₁ := pair_relation_modular_pair_constructions (p := p) (j := j) hm.2.2
  have disjoint_spans_preserved : Disjoint (pair_index_finset p j 0 1) (pair_index_finset p j m m') := disjoint_pair_finsets (by omega)
  have g := g₀.computable_pair_computable_function_closure_5_2 g₁ disjoint_spans_preserved
  have cone := filter_rel_image_nonempty R.H_dominates_image
  let A : product_finite_type → _ := fun ω => pair_zmod_lift p j 0 1 ω + pair_zmod_lift p j m m' ω
  let A' : product_finite_type → _ := fun ω => digit_pair_map p j 0 1 ω + digit_pair_map p j m m' ω
  obtain ⟨pi_pow_mem_A, -, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free (measurable_swap_pair g.pair_AD_satisfies))
  obtain ⟨prob_indep, -, indep_pair_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free (measurable_swap_pair ((distinct_pair_separated zero_ne_one).computable_pair_computable_function_closure_5_2 (distinct_pair_separated hm.2.2) disjoint_spans_preserved).pair_AD_satisfies))
  simp only [add_comm (pair_zmod_lift p j m m' _)] at pi_pow_mem_A iA
  simp only [add_comm (digit_pair_map p j m m' _)] at prob_indep indep_pair_bound
  replace indep_pair_bound : Indep A' (pair_zmod_lift p j 0 1) := indep_pair_bound.mono (fun _ _ e => e) fun _ _ e =>
    ((digit_extraction_map p (j + 1)).prodCongr (digit_extraction_map p (j + 1))).injective e
  have eA := independent_gaussian_additivity (W := W) (pair_map_indep_components pi_pow_mem_A).2.2
  have h_prob_indep_4 : uniform_random_variable (computable_pair_computable_function_closure_5_2 (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j 0) (modular_function_lifted_from_index p j m)) (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j 1) (modular_function_lifted_from_index p j m'))) := by
    convert prob_indep.comp (equiv_preserves_independence_probabilistic_independence_bounds ((digit_extraction_map p (j + 1)).symm.prodCongr (digit_extraction_map p (j + 1)).symm)) using 1
    funext ω
    simp [linear_combination_zmod, digit_pair_map]
  have eB := independent_gaussian_additivity (W := W) (indep_pair_iff_probabilistic_independence_bounds_2.1 h_prob_indep_4).2.2
  have bound_via_sequence_A : kernel_quotient_path_construction W A' = kernel_quotient_path_construction W (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j 0) (modular_function_lifted_from_index p j m)) ⊞₂ kernel_quotient_path_construction W (linear_combination_zmod 1 1 (modular_function_lifted_from_index p j 1) (modular_function_lifted_from_index p j m')) := by
    rw [← eB.1]
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', linear_combination_zmod, digit_pair_map] using e
  have k₀ := R.distinct_pair_in_family (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.distinct_pair_in_family (a := 1) (by omega) hd.2 (by omega)
  have threshold_k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (θ • kernel_quotient_path_construction W A') := cone.smul θ _ (bound_via_sequence_A ▸ cone.box _ k₀ _ k₁)
  have norm_sup : witt_congruence_pair Ξ (kernel_quotient_path_construction W A) (kernel_quotient_path_construction W A') := by
    rw [bound_via_sequence_A, show kernel_quotient_path_construction W A = _ from eA.1]
    exact (approximate_congruence_biconditional R.H_dominates_image k₀ k₁ (R.sum_of_shifted_vectors_satisfies_pairwise_condition hp (by omega) hd.1 (by omega)) (R.sum_of_shifted_vectors_satisfies_pairwise_condition hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : witt_congruence_pair Ξ u b := by
    rw [witt_congruence_pair, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.atom_in_empty_support hu) (g₀.atom_in_empty_support hb)]
    exact of_target
  have n₁ : witt_congruence_pair Ξ (u ⊞₂ θ • kernel_quotient_path_construction W A) (b ⊞₂ θ • kernel_quotient_path_construction W A') := (approximate_congruence_biconditional R.H_dominates_image index_degree threshold_k nu (valuation_approximation_nontrivial_torsion norm_sup θ)).2 (by
    rw [bregman_smul_right, bregman_smul_right, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure u, inner_prod_independent_families iA (loc_implies_of_map pi_pow_mem_A.1) (satisfies_probabilistic_independence_bounds_2 pi_pow_mem_A.1) hu,
      inner_prod_independent_families indep_pair_bound (loc_implies_of_map prob_indep.1) (satisfies_probabilistic_independence_bounds_2 prob_indep.1) hb])
  set B := partition_block.identity_basis (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m')
  have spec_inclusion_localization : measurable_wrt A (computable_pair_computable_function_closure_5_2 (pair_zmod_lift p j 0 1) (pair_zmod_lift p j m m')) := relation_composition_right (computable_pair_computable_function_closure_5_2 _ _) fun x => x.1 + x.2
  have h_measurable_shifted_pair : measurable_wrt A' (computable_pair_computable_function_closure_5_2 (pair_zmod_lift p j 0 1) (pair_zmod_lift p j m m')) :=
    relation_composition_right (computable_pair_computable_function_closure_5_2 _ _) fun x => Prod.map (digit_extraction_map p _) (digit_extraction_map p _) x.1 + Prod.map (digit_extraction_map p _) (digit_extraction_map p _) x.2
  have ou : B.is_pull_family u := is_relation_implies_modular_pair_constructions_3 g.is (hu.mono (relation_left_projection _ _))
  have open_ball : B.is_pull_family b := is_relation_implies_modular_pair_constructions_3 g.is (hb.mono (relation_left_projection _ _))
  have h_a_b_prop : B.is_pull_family (kernel_quotient_path_construction W A) := is_relation_implies_modular_pair_constructions_3 g.is ((satisfies_probabilistic_independence_bounds_2 pi_pow_mem_A.1).mono spec_inclusion_localization)
  have h_is_pull_family : B.is_pull_family (kernel_quotient_path_construction W A') := is_relation_implies_modular_pair_constructions_3 g.is ((satisfies_probabilistic_independence_bounds_2 prob_indep.1).mono h_measurable_shifted_pair)
  have mk_pair_from_group_elem : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (B.int_neg_primrec W) := by
    rw [eq_modular_pair_constructions]
    exact R.neg _ (Finset.union_subset (subset_residue (by omega) (by omega)) (subset_residue hd.1 hd.2))
  have kt : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (B.top W) := by
    obtain ⟨D⟩ := exp_tower_bound (W := W)
    have local_system_index_fintype : ∀ a < d, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (kernel_quotient_path_construction W (modular_function_lifted_from_index p j a)) := fun a ha =>
      weighted_measure_ones_equals_plain (D := D) (singleton_relation (p := p) (j := j) a).pair_AD_satisfies ▸ R.shifted_vector_is_feasible D (fun _ => measurable_bdd_above_condition.const 1) ha
    rw [g.is.top, (independent_gaussian_additivity (g₀.indep_pair_indep g₁ disjoint_spans_preserved)).1, (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.pair_AD_satisfies).2.2).1,
      (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 g₁.pair_AD_satisfies).2.2).1]
    exact cone.box _ (cone.box _ (local_system_index_fintype 0 (by omega)) _ (local_system_index_fintype 1 (by omega))) _ (cone.box _ (local_system_index_fintype m hd.1) _ (local_system_index_fintype m' hd.2))
  have k₂ := cone.box _ index_degree _ threshold_k
  rw [zmod_pair_indicator, digit_pair_indicator, combined_shift_definition, combined_shift_definition, ← eq_modular_pair_constructions, shift_distributivity ou h_a_b_prop, shift_distributivity open_ball h_is_pull_family]
  refine ⟨(approximate_congruence_biconditional R.H_dominates_image k₂ (cone.smul θ _ mk_pair_from_group_elem) n₁ (approximate_low_rank_exists_reflexive _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ mk_pair_from_group_elem)⟩
  have h₁ := triangle_inequality_with_weight (x := u ⊞₂ θ • kernel_quotient_path_construction W A) R.H_dominates_image k₂ kt
  have h₂ : _ + _ = _ := top_plus_implies ((ball_nonempty_closed B).1.box _ ou _ ((ball_nonempty_closed B).1.smul θ _ h_a_b_prop))
  have h₃ : _ + _ = _ := top_plus_implies ((ball_nonempty_closed B).1.box _ open_ball _ ((ball_nonempty_closed B).1.smul θ _ h_is_pull_family))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [bregman_smul_right, bregman_smul_right]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem on_union_of_indexed_sets {u : W.M.F} (hu : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) (shifted_indicator_add j θ u i) :=
  (indexed_set_nonempty_closed _).1.box _ (((pair_relation_modular_pair_constructions zero_ne_one).atom_in_empty_support hu).mono Finset.subset_union_left) _
    ((indexed_set_nonempty_closed _).1.smul θ _
      (combined_shift_orthogonality (pair_relation_modular_pair_constructions zero_ne_one) (pair_relation_modular_pair_constructions (by omega)) (disjoint_pair_finsets (by omega))))

theorem digit_value (D : dense_data_structure W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) u)
    (of_target : witt_congruence_pair (binary_split_indicator W j) u (digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_sum D (j + 1) γ' (modular_function_lifted_from_index p j 1)))
    (hξ : ξ = digit_weighted_sum D (j + 1) (γ - fun _ _ => θ) (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_sum D (j + 1) (γ' - fun _ _ => θ) (modular_function_lifted_from_index p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ norm_from_origin (map_stab (fun i => shifted_indicator_add j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ norm_from_origin ξ ^ 2 + C / (N + 1) ∧
      ∀ x, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1) x →
        transport_cost_probabilistic_independence_bounds (binary_split_indicator W j) x ξ ≤ dist x (map_stab (fun i => shifted_indicator_add j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.pair_AD_satisfies
  have data := (multi_convolution_form_decomposition (n := j + 1) D hγ θ).rel_prod_x (multi_convolution_form_decomposition (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (γ i)) → ∀ i, measurable_bdd_above_condition p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).sub_2 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (γ i)) → ∀ i, measurable_bdd_above_condition p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have stabilizer_fixed : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) ξ := hξ ▸ pair_map_preserves_equivalence (weighted_measure_well_defined (pos hγ)).eqv (weighted_measure_well_defined (pos hγ')).eqv g₀.pair_AD_satisfies
  have matrix_dim := (multi_convolution_additive_decomposition D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.pair_AD_satisfies).1
  rw [split, split, ← hξ, ← decomposition_modular_pair_constructions_3 D (γ ⊓ _)] at matrix_dim
  have hip : θ * inner_product_form ξ (kernel_quotient_path_construction W (digit_pair_map p j 0 1)) ≤
      inner_product_form ξ (rel_prod_x (multi_convolution_from_vector D (γ ⊓ fun _ _ => θ)) (multi_convolution_from_vector D (γ' ⊓ fun _ _ => θ)) (digit_pair_map p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (γ i)) → ∀ {L : product_finite_type → ZMod (p ^ (j + 1))}, uniform_random_variable L →
        inner_product_form (digit_weighted_sum D _ (γ - fun _ _ => θ) L) (digit_weighted_sum D _ (fun _ _ => θ) L) =
          inner_product_form (digit_weighted_sum D _ (γ - fun _ _ => θ) L) (digit_weighted_sum D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(weighted_measure_linearity (pos hγ) (fun _ => measurable_bdd_above_condition.const θ) 1 hL).2.2, (weighted_measure_linearity (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← bregman_smul_right, invariant_under_mutual_refinement (Z := digit_pair_map p j 0 1) (Z' := pair_zmod_lift p j 0 1) (relation_composition_right _ _) fun _ _ e =>
        ((digit_extraction_map p (j + 1)).prodCongr (digit_extraction_map p (j + 1))).injective e,
      (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.pair_AD_satisfies).2.2).1, smul_sup_x, ← multi_convolution_constant_profile D θ u₀, ← multi_convolution_constant_profile D θ u₁, decomposition_modular_pair_constructions_3, hξ,
      (multi_convolution_additive_decomposition D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.pair_AD_satisfies).2,
      (multi_convolution_additive_decomposition D (pos hγ) (pos hγ') (fun _ => measurable_bdd_above_condition.const θ) (fun _ => measurable_bdd_above_condition.const θ) g₀.pair_AD_satisfies).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨norm_from_origin (rel_prod_x (multi_convolution_from_vector D ((fun _ _ => θ) - γ)) (multi_convolution_from_vector D ((fun _ _ => θ) - γ')) (digit_pair_map p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subspace_existence W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.map_stab (distinct_pair_separated zero_ne_one) (J := fun i => pair_index_finset p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => distinct_pair_separated (by omega)) (fun i => disjoint_pair_finsets (by omega)) (fun i i' h => disjoint_pair_finsets (by omega))
    (stabilizer_fixed.mono fun _ _ e => ((digit_extraction_map p (j + 1)).prodCongr (digit_extraction_map p (j + 1))).injective e) hip N
  rw [← matrix_dim] at b₁ b₂
  have cone := filter_rel_image_nonempty R.H_dominates_image
  have step := fun i => R.perturbed_pair_preserves_feasibility_and_relation hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (pair_map_preserves_equivalence (weighted_measure_well_defined hγ).eqv (weighted_measure_well_defined hγ').eqv g₀.pair_AD_satisfies)
    (cone.box _ (R.shifted_vector_is_feasible D hγ (by omega)) _ (R.shifted_vector_is_feasible D hγ' (by omega))) of_target θ
  have d3 := partial_sum_metric_bound R.H_dominates_image (fun i => (step i).2) (fun i => (step i).1) N
  rw [partial_sum_congr_modular_pair_constructions (v := fun i => shifted_indicator_add j θ u (m + i)) fun i hi => by rw [min_eq_left hi, shifted_indicator_add],
    partial_sum_congr_modular_pair_constructions (u := fun i => _ ⊞₂ θ • digit_pair_indicator W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, seminorm_nonneg_probabilistic_independence_bounds _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [binary_split_indicator, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.atom_in_empty_support stabilizer_fixed), add_assoc]
  exact (seminorm_triangle_inequality_probabilistic_independence_bounds _ _ _ _).trans (add_le_add (seminorm_le_dist _ _ _) ((seminorm_triangle_inequality_probabilistic_independence_bounds _ _ _ _).trans
    (add_le_add le_rfl ((seminorm_le_dist _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
