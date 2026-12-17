module

public import Proofs.orthogonal_invariant_preservation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem cone_mem_cone (h : convex_hull_like_set 𝒦) : cone_structure_probabilistic_independence_bounds 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem finsum_empty_is_zero (u : σ → X) : box_finset_sum ∅ u = 0 := by simp [box_finset_sum]
theorem finsum_congr_probabilistic_independence_bounds (h : ∀ i ∈ s, u i = v i) : box_finset_sum s u = box_finset_sum s v := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem finsum_smul_distrib_probabilistic_independence_bounds (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • box_finset_sum s u = box_finset_sum s fun i => c • u i := by
  rw [box_finset_sum, box_finset_sum]
  induction s.toList with
  | nil => exact normed_smul_metric_space.norm_smul_zero c
  | cons a l ih => exact (smul_sup_x c _ _).trans (congrArg _ ih)

theorem shift_rearrange (h : convex_hull_like_set 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.shift_assoc hx hy (h.box _ hz _ hw), ← h.shift_assoc hy hz hw, add2_comm y z, h.shift_assoc hz hy hw,
    ← h.shift_assoc hx hz (h.box _ hy _ hw)]

theorem finsum_distrib (h : convex_hull_like_set 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) :
    (box_finset_sum s fun i => u i ⊞₂ v i) = box_finset_sum s u ⊞₂ box_finset_sum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => boolean_component_weight i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert h ha fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi), finset_barycenter_insert h ha hu, finset_barycenter_insert h ha boolean_component_weight,
      ih hu' hv', shift_rearrange h (hu a (by simp)) (boolean_component_weight a (by simp)) ((cone_mem_cone h).box_finset_sum hu') ((cone_mem_cone h).box_finset_sum hv')]

theorem constant_sum_scalar (h : convex_hull_like_set 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (box_finset_sum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finset_barycenter_insert h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← midpoint_smul_add, one_smul]

theorem midpoint_eval_additive (h : convex_hull_like_set 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    inner_product_form z (box_finset_sum s u) = ∑ i ∈ s, inner_product_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert h ha hu, h.add _ (hu a (by simp)) _ ((cone_mem_cone h).box_finset_sum hu') _ hz, ih hu', Finset.sum_insert ha]

theorem sum_map_embedding (h : convex_hull_like_set 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    box_finset_sum (t.map f) u = box_finset_sum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, finset_barycenter_insert h (by simpa using ha) (by simpa using hu), finset_barycenter_insert h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem range_sum_succ_decompose (h : convex_hull_like_set 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    box_finset_sum (Finset.range (n + 1)) u = box_finset_sum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, finset_barycenter_insert h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    add2_comm]
theorem range_sum_succ_decompose_head (h : convex_hull_like_set 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    box_finset_sum (Finset.range (n + 1)) u = u 0 ⊞₂ box_finset_sum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', finset_barycenter_insert h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    sum_map_embedding h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem range_sum_eq_univ_fin (h : convex_hull_like_set 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    box_finset_sum (Finset.range n) u = box_finset_sum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, sum_map_embedding h _ fun i _ => hu _ i.2]
  rfl
theorem range_sum_truncate_zeros (h : convex_hull_like_set 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : box_finset_sum (Finset.range n) u = box_finset_sum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [range_sum_succ_decompose h mem, h0 n hj n.lt_succ_self, infop_zero_right, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem complement_pair_convex {n n' : X} (h : n ⊞₂ n' = 0) : cone_structure_probabilistic_independence_bounds {z | sieve_parameter_conditions n n' z} :=
  ⟨dist_relation_zero n n', fun c _ hx => sieve_parameter_conditions.smul hx c, fun _ hx _ hy => sieve_parameter_conditions.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
theorem finset_sum_complement_pair {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (H_dominates_image : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, sieve_parameter_conditions (n i) (n' i) (n l) ∧ sieve_parameter_conditions (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, is_nonpositive_on_special_set (n i) ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 (n i)) (hn' : ∀ i ∈ s, is_nonpositive_on_special_set (n' i) ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 (n' i)) :
    box_finset_sum s n ⊞₂ box_finset_sum s n' = 0 ∧ is_nonpositive_on_special_set (box_finset_sum s n) ∧ is_nonpositive_on_special_set (box_finset_sum s n') ∧
      ∀ z, (∀ i ∈ s, sieve_parameter_conditions (n i) (n' i) z) → sieve_parameter_conditions (box_finset_sum s n) (box_finset_sum s n') z := by
  simp only [← Finset.mem_toList] at H_dominates_image comm hn hn' ⊢
  unfold box_finset_sum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, sieve_parameter_conditions (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        sieve_parameter_conditions (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ is_nonpositive_on_special_set ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      is_nonpositive_on_special_set ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, sieve_parameter_conditions (n i) (n' i) z) →
        sieve_parameter_conditions ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨dist_relation_zero _ _, dist_relation_zero _ _⟩, infop_zero_right _, fun q _ => (inner_zero_right_normed_cone_structure_2 q).le,
      fun q _ => (inner_zero_right_normed_cone_structure_2 q).le, fun z _ => by simp [sieve_parameter_conditions]⟩
  | cons a l ih =>
    obtain ⟨eval_with_bound, f_h_orthogonality_nonzero_coeff, phi_satisfies_property, nonpos_on_special, step_bound_transfer⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := box_product_relation (H_dominates_image a ha) f_h_orthogonality_nonzero_coeff (eval_with_bound a ha).1 (eval_with_bound a ha).2
    have shift := fun {x : W.M.F} (hx : is_nonpositive_on_special_set x) (k : sieve_parameter_conditions (n a) (n' a) x) =>
      orthogonal_complement_add_preserves_norm (H_dominates_image a ha) (hn a ha) (hn' a ha) hx ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff (H_dominates_image a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨sieve_parameter_conditions.box (H_dominates_image i hi) (comm i hi a ha).1 (eval_with_bound i hi).1,
      sieve_parameter_conditions.box (H_dominates_image i hi) (comm i hi a ha).2 (eval_with_bound i hi).2⟩, ?_⟩
    rw [add2_comm (n a), add2_comm (n' a)]
    exact ⟨sum, (shift phi_satisfies_property (eval_with_bound a ha).1).1, (shift nonpos_on_special (eval_with_bound a ha).2).2, fun z hz => both z (hz a ha) (step_bound_transfer z hz)⟩

variable {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
omit [W.IsDense] in
theorem zero_is_nonzero_element : is_nonpositive_on_special_set (0 : W.M.F) := fun q _ => (inner_zero_right_normed_cone_structure_2 q).le
theorem indep_collapse_left (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z' y) (hu : stabilizer_of_fixed_point Z' u) :
    inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  simpa using (pythagorean_independent_families h hN zero_is_nonzero_element (by simpa using hN) hx (config_range_nonempty_closed Z).1.zero hy hu).2.1
theorem indep_pairing_bilinear_expansion (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y')
    (a b : ℝ≥0) : inner_product_form (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm_from_origin x ^ 2 + inner_product_form y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (pythagorean_independent_families h (hN.smul a) (hN.smul b) (midpoint_smul_add a b x ▸ hN.smul _) ((config_range_nonempty_closed Z).1.smul a _ hx)
    ((config_range_nonempty_closed Z).1.smul b _ hx) hy hy').2
  rwa [smul_distance_invariant, inner_self_eq_norm_sq_normed_cone_structure_2, midpoint_smul_add] at this
theorem lift_box_private_bound (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : is_nonpositive_on_special_set F) (hF : stabilizer_of_fixed_point Z F) (h_stabilizer_3 : stabilizer_of_fixed_point Z' Ξ) (hx : stabilizer_of_fixed_point Z' x)
    (hy : stabilizer_of_fixed_point Z' y) (c : ℝ≥0) (hn : witt_congruence_pair Ξ x y) : witt_congruence_pair (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (config_range_nonempty_closed (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, stabilizer_of_fixed_point Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [smul_sup_x, ← mul_smul, ← (indep_pairing_bilinear_expansion h hN hF hz (cone.smul t _ h_stabilizer_3) 1 (t * c)).2, one_smul]
  rw [witt_congruence_pair, transport_cost_probabilistic_independence_bounds, ← hn, transport_cost_probabilistic_independence_bounds]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (isometry_and_assoc_independent h (hN.smul _) ((config_range_nonempty_closed Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ h_stabilizer_3))
    (cone.box _ hy _ (cone.smul t _ h_stabilizer_3))).1

end entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
