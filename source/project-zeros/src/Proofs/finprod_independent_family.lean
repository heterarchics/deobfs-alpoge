module

public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

namespace conditional_lift_independence

section Flat

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def independent_family_independent_family_triangular_decomposition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, convex_hull_like_set 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finsum_empty_is_zero (u : σ → X) : span_of_finset_pairwise ∅ u = 0 := by
  simp [span_of_finset_pairwise]

theorem finprod_singleton (a : σ) (u : σ → X) : span_of_finset_pairwise {a} u = u a := by
  simp [span_of_finset_pairwise, op_zero_right]

theorem finset_sum_congr_modular_pair_constructions (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem independent_family_independent_family_triangular_decomposition.mono (h : independent_family_independent_family_triangular_decomposition s u) (ht : t ⊆ s) : independent_family_independent_family_triangular_decomposition t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem independent_family_independent_family_triangular_decomposition.finprod_insert [DecidableEq σ] {a : σ} (h : independent_family_independent_family_triangular_decomposition (insert a s) u) (ha : a ∉ s) :
    span_of_finset_pairwise (insert a s) u = u a ⊞₂ span_of_finset_pairwise s u := by
  obtain ⟨_, hK, hu⟩ := h; exact independent_sum_insert hK ha hu

theorem independent_family_independent_family_triangular_decomposition.erase [DecidableEq σ] {a : σ} (h : independent_family_independent_family_triangular_decomposition s u) (ha : a ∈ s) :
    span_of_finset_pairwise s u = u a ⊞₂ span_of_finset_pairwise (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← independent_family_independent_family_triangular_decomposition.finprod_insert (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem independent_family_independent_family_triangular_decomposition.finprod_erase_two [DecidableEq σ] {a b : σ} (h : independent_family_independent_family_triangular_decomposition s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : span_of_finset_pairwise s u = (u a ⊞₂ u b) ⊞₂ span_of_finset_pairwise ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.associativity_x (hu a ha) (hu b hb) (convex_cone_with_addition.span_of_finset_pairwise ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem independent_family_independent_family_triangular_decomposition.map {s : Finset τ} (e : τ ↪ σ) (h : independent_family_independent_family_triangular_decomposition (s.map e) u) :
    span_of_finset_pairwise (s.map e) u = span_of_finset_pairwise s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [span_of_finset_pairwise]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [independent_sum_insert hK (by simpa using ha) (by simpa using hu), ih hu.2,
      independent_sum_insert hK ha (by simpa using hu)]; rfl

theorem independent_family_independent_family_triangular_decomposition.coe (h : independent_family_independent_family_triangular_decomposition s u) : span_of_finset_pairwise s u = span_of_finset_pairwise Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := independent_family_independent_family_triangular_decomposition.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem finprod_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    span_of_finset_pairwise s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [span_of_finset_pairwise, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [op_zero_right, midpoint_zero_left, eq_comm]

end Flat

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {σ Γ : Type} {Z : σ → product_finite_type → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem zero_is_in_cone : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => by rw [zero_cone_shift_subtraction_properties]

structure pair_integral_fixed (E : product_finite_type → Γ) (x x' : W.M.F) : Prop where
  apply_satisfies : is_nonpositive_on_special_set x
  nonpos_on_special_5 : is_nonpositive_on_special_set x'
  box : is_nonpositive_on_special_set (x ⊞₂ x')
  fix : stabilizer_of_coloring E x
  fix' : stabilizer_of_coloring E x'

theorem pair_integral_fixed.symm {E : product_finite_type → Γ} {x x' : W.M.F} (h : pair_integral_fixed E x x') : pair_integral_fixed E x' x :=
  ⟨h.nonpos_on_special_5, h.apply_satisfies, op_commutativity x x' ▸ h.box, h.fix', h.fix⟩

theorem pair_integral_fixed_zero {E : product_finite_type → Γ} {x : W.M.F} (h : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring E x) : pair_integral_fixed E x 0 :=
  ⟨h, zero_is_in_cone, by rwa [op_zero_right], hx, fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g⟩

theorem pair_integral_fixed_diag {E : product_finite_type → Γ} {x : W.M.F} (h : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring E x) : pair_integral_fixed E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, op_smul_add, one_add_one_eq_two, inner_smul_left_nnreal]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem independent_family_measure_property (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : s => Z i)
    (hx : ∀ i ∈ s, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring (Z i) (x i)) : independent_family_independent_family_triangular_decomposition s x := by
  obtain ⟨C, hC, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem indep_element_vs_subset [DecidableEq σ] {Z : σ → product_finite_type → Γ} {s t : Finset σ} {a : σ}
    (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : s => Z i) (height_one_spectrum_of_maximal : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.cardinality_injection_bound
  have e : ∀ {Δ : Type} (Y : product_finite_type → Δ), loc_action g⁻¹ (loc_action g Y) = Y := fun Y => by
    simpa using independent_family_measure.rename_involutive g⁻¹ Y
  have h := (indep_of_disjoint_index_sets (not_indep_x ⟨a, ha⟩) (Z' := loc_action g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, height_one_spectrum_of_maximal i.2⟩) (fun x y hxy => funext fun i =>
      not_indep_x ⟨i, height_one_spectrum_of_maximal i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).loc_action g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem measurable_product_map {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, stabilizer_of_coloring (Z i) (x i)) :
    stabilizer_of_coloring (fun ω (i : t) => Z i ω) (span_of_finset_pairwise t x) := fun g hg => by
  rw [smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem product_map_conditional_expectation (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : s => Z i) (hx : ∀ i ∈ s, pair_integral_fixed (Z i) (x i) (x' i)) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s x) ∧ inner_product_form (span_of_finset_pairwise s x) (span_of_finset_pairwise s x') = ∑ i ∈ s, inner_product_form (x i) (x' i) ∧
      span_of_finset_pairwise s x ⊞₂ span_of_finset_pairwise s x' = span_of_finset_pairwise s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, is_nonpositive_on_special_set (y i) ∧ stabilizer_of_coloring (Z i) (y i)) =>
    independent_family_measure_property one_point_weighted_sum_probabilistic_independence_bounds hy
  have F₁ := F x fun i hi => ⟨(hx i hi).apply_satisfies, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).nonpos_on_special_5, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [smul_add_distributive, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, is_nonpositive_on_special_set (span_of_finset_pairwise t x) ∧ inner_product_form (span_of_finset_pairwise t x) (span_of_finset_pairwise t x') = ∑ i ∈ t, inner_product_form (x i) (x' i) ∧
      span_of_finset_pairwise t x ⊞₂ span_of_finset_pairwise t x' = span_of_finset_pairwise t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [finsum_empty_is_zero, inner_zero_right_normed_cone_structure_3, op_zero_right] using zero_is_in_cone (W := W)
  | insert a t hat ih =>
    intro hsub
    have height_one_spectrum_of_maximal := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨opaque_X_property_from_group_data, hip, height_product_bound_height_invariance_and_dependence⟩ := ih height_one_spectrum_of_maximal
    have hind := indep_element_vs_subset one_point_weighted_sum_probabilistic_independence_bounds height_one_spectrum_of_maximal (hsub (Finset.mem_insert_self a t)) hat
    have hfix := measurable_product_map (Z := Z) fun i hi => (hx i (height_one_spectrum_of_maximal hi)).fix
    obtain ⟨-, hq_applied_2, h_indep_10⟩ := pythagorean_indep_families hind h₁ h₂ h₃ h₄ h₅ hfix
      (measurable_product_map (Z := Z) fun i hi => (hx i (height_one_spectrum_of_maximal hi)).fix')
    rw [(F₁.mono hsub).finprod_insert hat, (F₂.mono hsub).finprod_insert hat, (F₃.mono hsub).finprod_insert hat,
      Finset.sum_insert hat, hq_applied_2, h_indep_10, hip, height_product_bound_height_invariance_and_dependence]
    exact ⟨(indep_box_projection_eq hind h₁ h₄ hfix).2 opaque_X_property_from_group_data, rfl, rfl⟩

theorem product_map_single_coord_update [DecidableEq σ] (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : s => Z i)
    (hx : ∀ i ∈ s, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : pair_integral_fixed (Z a) (x a) y) : inner_product_form (span_of_finset_pairwise s x) y = inner_product_form (x a) y ∧
      span_of_finset_pairwise s x ⊞₂ y = span_of_finset_pairwise s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, height_product_bound_height_invariance_and_dependence⟩ := product_map_conditional_expectation one_point_weighted_sum_probabilistic_independence_bounds (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using pair_integral_fixed_zero (E := Z i) (hx i hi).1 (hx i hi).2
  rw [finprod_single ha y] at hip height_product_bound_height_invariance_and_dependence
  refine ⟨hip.trans ?_, height_product_bound_height_invariance_and_dependence.trans ?_⟩
  · simp [apply_ite, inner_zero_right_normed_cone_structure_3, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, op_zero_right]

end conditional_lift_independence

end entropy_decomposition_determinant.probabilistic_independence_bounds
