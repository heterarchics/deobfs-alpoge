module
public import Proofs.weighted_entropy_sections
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction
public import Proofs.independent_family_props
public import Proofs.renaming_dependent_functions
public import Proofs.probabilistic_independence_isometry
public import Proofs.probabilistic_independence_bounds_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K)

theorem local_zeta_distance_bound {Γ : Type} [Fintype Γ] {Z Z' : saturation_set → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : probability_x (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (gamma_condition W Z) (gamma_condition W Z') ≤ 2 * mutual_info_fano_fintype τ T := by
  set perm_cond_apply := probability_x (fun ω => Z ω ≠ Z' ω) with hpe
  have perm_cond_nonneg : 0 ≤ perm_cond_apply := by simp only [hpe, probability_x]; exact MeasureTheory.measureReal_nonneg
  have g_nonzero_tau : 0 ≤ τ := perm_cond_nonneg.trans hτ
  have hcard : ∀ Y : saturation_set → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := entropy_difference_bound_probabilistic_independence_bounds h h' (hcard Z)
  have h2 := entropy_difference_bound_probabilistic_independence_bounds h' h (hcard Z')
  have hsym : probability_x (fun ω => Z' ω ≠ Z ω) = perm_cond_apply := by simp only [hpe, ne_comm]
  have h_lift_preserves_pair : H (pair_height_add Z' Z) = H (pair_height_add Z Z') := by
    apply le_antisymm
    · exact entropy_deterministic_map (h.pair_height_add h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact entropy_deterministic_map (h'.pair_height_add h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have h_binomial_expansion : Real.binEntropy perm_cond_apply ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨perm_cond_nonneg, by linarith⟩ ⟨g_nonzero_tau, by linarith⟩ hτ
  have nonvanishing_log_representation : perm_cond_apply * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) g_nonzero_tau
  have hA : H (pair_height_add Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (pair_height_add Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← h_lift_preserves_pair]; rw [hsym] at h2; linarith
  calc dist (gamma_condition W Z) (gamma_condition W Z') ≤ √(H (pair_height_add Z Z') - H Z') + √(H (pair_height_add Z Z') - H Z) := dist_W_triangle_bound h h'
    _ ≤ mutual_info_fano_fintype τ T + mutual_info_fano_fintype τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * mutual_info_fano_fintype τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

theorem scalar_mul_diameter (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, normed_smul_metric_space.box_equivariant, ih]

theorem diameter_singleton_support [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : span_of_finset_pairwise s u = u j := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, normed_smul_metric_space.midpoint_zero_left]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem foldr_sum_in_convex_set {𝒦 : Set X} (h : convex_hull_like_set 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem finsum_mem_cone {𝒦 : Set X} (h : convex_hull_like_set 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    span_of_finset_pairwise s u ∈ 𝒦 :=
  foldr_sum_in_convex_set h _ hu

theorem four_element_rearrangement {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.shift_associativity ha hA (h.box _ hb _ hB), ← h.shift_associativity hA hb hB, op_commutativity A b, h.shift_associativity hb hA hB,
    ← h.shift_associativity ha hb (h.box _ hA _ hB)]

theorem pointwise_add_distrib {𝒦 : Set X} (h : convex_hull_like_set 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i, v i ∈ 𝒦) : span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v = span_of_finset_pairwise s fun i => u i ⊞₂ v i := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, four_element_rearrangement h (hu a) (foldr_sum_in_convex_set h l hu) (boolean_component_weight a) (foldr_sum_in_convex_set h l boolean_component_weight)]

theorem pairing_with_sum {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : fin_sum_inclusion z (span_of_finset_pairwise s u) = ∑ i ∈ s, fin_sum_inclusion z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (foldr_sum_in_convex_set h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, saturation_set → Γ j}

omit [Fintype ι] in
theorem integral_over_list_factorization {I : ι → Finset pair_index_type_entropy_decomposition_determinant} (not_indep_x : ∀ j, DependsOn (Z j) (I j : Set pair_index_type_entropy_decomposition_determinant))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    gamma_condition W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => gamma_condition W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← W_const_eq_zero (W := W) ()]
    exact W_eq_of_mutual_equiv (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set pair_index_type_entropy_decomposition_determinant) := by
      intro x y hxy
      funext j
      exact not_indep_x j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (indep_pair_map_add_and_orthogonal (W := W) (indep_of_disjoint_index_sets (not_indep_x a) hdl hdis)).1]
    apply W_eq_of_mutual_equiv
    · intro ω ω' e
      simp only [pair_height_add, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem integral_over_finset_factorization {I : ι → Finset pair_index_type_entropy_decomposition_determinant} (not_indep_x : ∀ j, DependsOn (Z j) (I j : Set pair_index_type_entropy_decomposition_determinant))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    gamma_condition W (fun ω j => Z j ω) = span_of_finset_pairwise Finset.univ fun j => gamma_condition W (Z j) := by
  unfold span_of_finset_pairwise
  rw [← integral_over_list_factorization W not_indep_x hd _ (Finset.nodup_toList _)]
  apply W_eq_of_mutual_equiv
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem locality_of_product_family (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem independent_integrals_orthogonal (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    fin_sum_inclusion (gamma_condition W (Z j)) (gamma_condition W (Z k)) = 0 := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  rw [← smul_preserves_distance g, W_equivariance g (hL j), W_equivariance g (hL k)]
  exact (indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets (not_indep_x j) (not_indep_x k) (hd hjk))).2

private theorem core_linear_map (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.zero_probabilistic_independence_bounds
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih]

theorem core_map_preserves_weighted_sum (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.core_morphism_map (convex_combination_probabilistic_independence_bounds_3 c.W' Z t) = convex_combination_probabilistic_independence_bounds_3 W Z t := by
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [core_linear_map]
  congr 1
  funext j
  rw [c.nnonneg_smul, c.localized_construction (hL j)]

theorem integrals_belong_to_compact_set (c : Core W) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, convex_hull_like_set 𝒦 ∧ ∀ j, gamma_condition c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := c.W') one_point_weighted_sum_probabilistic_independence_bounds (x := fun j => gamma_condition c.W' (Z j))
    fun j => ⟨loc_implies_of_construction (hL j), W_Z_satisfies_predicate (hL j)⟩
  exact ⟨𝒦, cone_indep_bounds, hmem⟩

theorem pairing_with_weighted_sum_expansion {𝒦 : Set W.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) (hmem : ∀ j, gamma_condition W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : fin_sum_inclusion z (convex_combination_probabilistic_independence_bounds_3 W Z s) = ∑ j, (s j : ℝ) * fin_sum_inclusion z (gamma_condition W (Z j)) := by
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [pairing_with_sum cone_indep_bounds hz _ fun i => cone_indep_bounds.smul _ _ (hmem i)]
  simp only [normed_smul_metric_space.inner_smul_right_normed_cone_structure]

theorem weighted_sum_smul_linearity (c : ℝ≥0) (t : ι → ℝ≥0) : convex_combination_probabilistic_independence_bounds_3 W Z (c • t) = c • convex_combination_probabilistic_independence_bounds_3 W Z t := by
  simp only [convex_combination_probabilistic_independence_bounds_3, scalar_mul_diameter, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem weighted_sum_single_index [DecidableEq ι] (j : ι) (c : ℝ≥0) : convex_combination_probabilistic_independence_bounds_3 W Z (Pi.single j c) = c • gamma_condition W (Z j) := by
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [diameter_singleton_support _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem pair_quantity_additive (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    convex_combination_probabilistic_independence_bounds_3 W Z (t + t') = convex_combination_probabilistic_independence_bounds_3 W Z t ⊞₂ convex_combination_probabilistic_independence_bounds_3 W Z t' := by
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_3 hK W
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := integrals_belong_to_compact_set W c one_point_weighted_sum_probabilistic_independence_bounds hL
  rw [← core_map_preserves_weighted_sum W c hL, ← core_map_preserves_weighted_sum W c hL, ← core_map_preserves_weighted_sum W c hL, ← c.additive_probabilistic_independence_bounds]
  congr 1
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [pointwise_add_distrib cone_indep_bounds _ (fun i => cone_indep_bounds.smul _ _ (hmem i)) fun i => cone_indep_bounds.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, normed_smul_metric_space.op_smul_add]

theorem lift_pairing_formula_lift_interpolation_and_zmod_reduction (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    fin_sum_inclusion (convex_combination_probabilistic_independence_bounds_3 W Z t) (convex_combination_probabilistic_independence_bounds_3 W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_3 hK W
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := integrals_belong_to_compact_set W c one_point_weighted_sum_probabilistic_independence_bounds hL
  rw [← core_map_preserves_weighted_sum W c hL, ← core_map_preserves_weighted_sum W c hL, (c.embedding_preserves_gram_and_norm _ _).1]
  have hm : convex_combination_probabilistic_independence_bounds_3 c.W' Z t ∈ 𝒦 := finsum_mem_cone cone_indep_bounds _ fun i => cone_indep_bounds.smul _ _ (hmem i)
  rw [pairing_with_weighted_sum_expansion c.W' cone_indep_bounds hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric, pairing_with_weighted_sum_expansion c.W' cone_indep_bounds hmem (hmem k), Finset.sum_eq_single k]
  · rw [normed_smul_metric_space.norm_sq_eq_sq_norm, norm_sq_W_eq_H (hL k)]
    ring
  · intro j _ hjk
    rw [independent_integrals_orthogonal c.W' one_point_weighted_sum_probabilistic_independence_bounds hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem scale_one_gives_second (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) : convex_combination_probabilistic_independence_bounds_3 W Z 1 = gamma_condition W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  apply MulAction.injective g
  simp only [convex_combination_probabilistic_independence_bounds_3, smul_finite_sum, Pi.one_apply, one_smul]
  rw [W_equivariance g (locality_of_product_family hL)]
  have h1 : (fun j => g • gamma_condition W (Z j)) = fun j => gamma_condition W (loc_action g (Z j)) := funext fun j => W_equivariance g (hL j)
  rw [h1]
  exact (integral_over_finset_factorization W (Z := fun j => loc_action g (Z j)) not_indep_x hd).symm

end additive_combinatorics_sieve
