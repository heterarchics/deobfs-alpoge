module

public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
open normed_smul_metric_space katet_metric_space
section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem cone_mem_cone (h : convex_hull_like_set 𝒦) : convex_cone_with_addition 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem finsum_empty_is_zero (u : σ → X) : span_of_finset_pairwise ∅ u = 0 := by simp [span_of_finset_pairwise]
theorem finset_sum_congr_modular_pair_constructions (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  rw [span_of_finset_pairwise, span_of_finset_pairwise, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem scalar_mul_sum_commutes (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  simp only [span_of_finset_pairwise]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [smul_dist_add, ih]
theorem shift_rearrangement (h : convex_hull_like_set 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.associativity_x (h.box _ hx _ hy) hz hw, h.associativity_x hx hy hz, op_commutativity y z, ← h.associativity_x hx hz hy,
    h.associativity_x (h.box _ hx _ hz) hy hw]
theorem finset_sum_distributes (h : convex_hull_like_set 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) :
    (span_of_finset_pairwise s fun i => u i ⊞₂ v i) = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨twisted_action_on_triple, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, perm_action_def⟩ := (Finset.forall_mem_insert _ _ _).1 boolean_component_weight
    rw [independent_sum_insert h ha fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi), independent_sum_insert h ha hu,
      independent_sum_insert h ha boolean_component_weight, ih us perm_action_def, shift_rearrangement h twisted_action_on_triple va ((cone_mem_cone h).span_of_finset_pairwise us) ((cone_mem_cone h).span_of_finset_pairwise perm_action_def)]
theorem finsum_const (h : convex_hull_like_set 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (span_of_finset_pairwise s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [independent_sum_insert h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← op_smul_add, one_smul]
theorem pairing_with_sum (h : convex_hull_like_set 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    inner_product_form z (span_of_finset_pairwise s u) = ∑ i ∈ s, inner_product_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨twisted_action_on_triple, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [independent_sum_insert h ha hu, h.add _ twisted_action_on_triple _ ((cone_mem_cone h).span_of_finset_pairwise us) _ hz, ih us, Finset.sum_insert ha]
theorem sum_embedding_map (h : convex_hull_like_set 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : span_of_finset_pairwise (t.map f) u = span_of_finset_pairwise t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨twisted_action_on_triple, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, independent_sum_insert h (by simpa using ha), independent_sum_insert h ha hu, ih us]
    simpa using ⟨twisted_action_on_triple, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem finsum_range_succ (h : convex_hull_like_set 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    span_of_finset_pairwise (Finset.range (n + 1)) u = span_of_finset_pairwise (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [independent_sum_insert h Finset.notMem_range_self hu', op_commutativity]
theorem finsum_range_succ_zero (h : convex_hull_like_set 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    span_of_finset_pairwise (Finset.range (n + 1)) u = u 0 ⊞₂ span_of_finset_pairwise (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [independent_sum_insert h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (sum_embedding_map h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem finsum_range_eq_univ_fin (h : convex_hull_like_set 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    span_of_finset_pairwise (Finset.range n) u = span_of_finset_pairwise Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact sum_embedding_map h _ fun i _ => hu i i.isLt
theorem finsum_range_truncate (h : convex_hull_like_set 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : span_of_finset_pairwise (Finset.range n) u = span_of_finset_pairwise (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [finsum_range_succ h hK, h0 m hjm (by omega), op_zero_right, ih fun i hi hi' => h0 i hi (by omega)]
theorem midpoint_set_nonempty {n n' : X} (h : n ⊞₂ n' = 0) : convex_cone_with_addition {z | valid_params_probabilistic_independence_bounds n n' z} :=
  ⟨relation_at_zero n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
omit [W.IsDense] in
theorem zero_is_in_cone : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => (zero_cone_shift_subtraction_properties p).le
theorem finsum_pairwise_zero {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (top_relation : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, valid_params_probabilistic_independence_bounds (n i) (n' i) (n l) ∧ valid_params_probabilistic_independence_bounds (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, is_nonpositive_on_special_set (n i) ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 (n i)) (hn' : ∀ i ∈ s, is_nonpositive_on_special_set (n' i) ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 (n' i)) :
    span_of_finset_pairwise s n ⊞₂ span_of_finset_pairwise s n' = 0 ∧ is_nonpositive_on_special_set (span_of_finset_pairwise s n) ∧ is_nonpositive_on_special_set (span_of_finset_pairwise s n') ∧
      ∀ z, (∀ i ∈ s, valid_params_probabilistic_independence_bounds (n i) (n' i) z) → valid_params_probabilistic_independence_bounds (span_of_finset_pairwise s n) (span_of_finset_pairwise s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ is_nonpositive_on_special_set x ∧ is_nonpositive_on_special_set x' ∧ (∀ b ∈ s, valid_params_probabilistic_independence_bounds (n b) (n' b) x ∧ valid_params_probabilistic_independence_bounds (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, valid_params_probabilistic_independence_bounds (n i) (n' i) z) → valid_params_probabilistic_independence_bounds x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨op_zero_right 0, zero_is_in_cone, zero_is_in_cone, fun _ _ => ⟨relation_at_zero _ _, relation_at_zero _ _⟩,
      fun z _ => by simp [valid_params_probabilistic_independence_bounds]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, int_mv_polynomial_eval⟩ := relation_pair_compatibility (top_relation a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : is_nonpositive_on_special_set x) (k : valid_params_probabilistic_independence_bounds (n a) (n' a) x) =>
      normed_add_smul_orthogonal_both (top_relation a ha) (hn a ha) (hn' a ha) hx ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition (top_relation a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, op_commutativity (n a), op_commutativity (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (top_relation b hb) (comm b hb a ha).1,
        (hp b hb).2.box (top_relation b hb) (comm b hb a ha).2⟩, fun z hz' => int_mv_polynomial_eval z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
theorem inner_bary_indep (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y)
    (hu : stabilizer_of_coloring Z' u) : inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  have := (pythagorean_indep_families h hN zero_is_in_cone (by rwa [op_zero_right]) hx (fixed_set_of_cocycle_nonempty_closed Z).1.zero hy hu).2.1
  rwa [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at this
theorem inner_bary_indep_pair (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y)
    (hy' : stabilizer_of_coloring Z' y') (a b : ℝ≥0) : inner_product_form (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm_from_origin x ^ 2 + inner_product_form y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := pythagorean_indep_families h (hN.smul a) (hN.smul b) (by rw [op_smul_add]; exact hN.smul _)
    ((fixed_set_of_cocycle_nonempty_closed Z).1.smul a x hx) ((fixed_set_of_cocycle_nonempty_closed Z).1.smul b x hx) hy hy'
  rw [smul_invariant_dist, norm_sq_eq_sq_norm, op_smul_add] at this
  exact this.2
theorem lift_additive_approximation (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : is_nonpositive_on_special_set F) (hF : stabilizer_of_coloring Z F) (h_stabilizer_36 : stabilizer_of_coloring Z' Ξ)
    (hx : stabilizer_of_coloring Z' x) (hy : stabilizer_of_coloring Z' y) (c : ℝ≥0) (hn : corner_distance_structure Ξ x y) :
    corner_distance_structure (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (fixed_set_of_cocycle_nonempty_closed Z').1.smul t Ξ h_stabilizer_36
  have key : ∀ (t : ℝ≥0) {w}, stabilizer_of_coloring Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [smul_dist_add, smul_smul, ← (inner_bary_indep_pair h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold corner_distance_structure shifted_distance_infimum at hn ⊢
  simp only [key _ hx, key _ hy, (dist_add_indep_eq h (hN.smul _) ((fixed_set_of_cocycle_nonempty_closed Z).1.smul _ F hF)
    ((fixed_set_of_cocycle_nonempty_closed Z').1.box _ hx _ (ht _)) ((fixed_set_of_cocycle_nonempty_closed Z').1.box _ hy _ (ht _))).1]
  exact hn
end entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
