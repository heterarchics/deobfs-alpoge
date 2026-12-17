module

public import Proofs.convex_finsum_properties
public import Proofs.zmod_digit_extraction
public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
open normed_smul_metric_space katet_metric_space

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem loc_composed_measurable (f : Γ → Δ) (Z : product_finite_type → Γ) : measurable_wrt (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem indep_left (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (shifted_pair Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem indep_right (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (shifted_pair Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem bijective_map_preserves_independent {E : product_finite_type → Γ} (h : uniform_random_variable E) {f : Γ → Δ} (hf : Function.Bijective f) : uniform_random_variable (f ∘ E) :=
  h.comp (equiv_is_valid (Equiv.ofBijective f hf))
theorem approximation_mapsto_under_morphisms {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : uniform_fiber_cardinality f) (hf' : uniform_fiber_cardinality f') : uniform_random_variable (shifted_pair (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u.comp hf, u'.comp hf', i.mono (loc_composed_measurable f E) (loc_composed_measurable f' E')⟩
theorem pairwise_indep_sum [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') := bijective_map_preserves_independent h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem exists_basis_x {E : product_finite_type → Γ} (h : uniform_random_variable E) : ∃ B : partition_block, B.Is E :=
  (uniform_random_variable.indep_implies_exists_basis h (exists_independent_rename Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def digit_extraction_family (s : Finset ℕ) {q : ℕ} (E : product_finite_type → ZMod q) : product_finite_type → s → ZMod p := fun ω i => tensor_decomposition_constrained p i (E ω)
theorem digits_determine_zmod {x y : ZMod (p ^ j)} (h : ∀ i < j, tensor_decomposition_constrained p i x = tensor_decomposition_constrained p i y) : x = y :=
  (digit_bijective _).1 (funext fun i => h i i.2)
theorem truncation_iff_low_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    residual_map p i x = residual_map p i y ↔ ∀ l < i, tensor_decomposition_constrained p l x = tensor_decomposition_constrained p l y := by
  refine ⟨fun e l hl => ?_, fun h => digits_determine_zmod fun l hl => ?_⟩
  · rw [← digit_of_reduction hl hi x, e, digit_of_reduction hl hi y]
  · rw [digit_of_reduction hl hi, digit_of_reduction hl hi]; exact h l hl
theorem division_iff_high_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → tensor_decomposition_constrained p l x = tensor_decomposition_constrained p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [tensor_decomposition_constrained, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (digits_determine_zmod fun m hm => ?_)
  simpa only [tensor_decomposition_constrained, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem truncation_compatibility_convex_finset_sum_and_digit_independence_3 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    residual_map p j (divide_to_zmod_p_pow_j p n x) = divide_to_zmod_p_pow_j p j (residual_map p (j + 1) x) := digits_determine_zmod fun l hl => by
  rw [digit_of_reduction hl h, digit_shift, digit_shift, digit_of_reduction (by omega : l + 1 < j + 1) (by omega)]
variable {E : product_finite_type → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem approximation_digit_family_iff {Γ : Type} {Z : product_finite_type → Γ} : measurable_wrt (digit_extraction_family p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, tensor_decomposition_constrained p i (E ω) = tensor_decomposition_constrained p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem digit_family_approximates_sufficient {Γ : Type} {Z : product_finite_type → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, tensor_decomposition_constrained p i (E ω) = tensor_decomposition_constrained p i (E ω')) → Z ω = Z ω') : measurable_wrt Z (digit_extraction_family p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem subset_digit_families_approximate (h : s ⊆ t) : measurable_wrt (digit_extraction_family p s E) (digit_extraction_family p t E) :=
  approximation_digit_family_iff.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem single_digit_approximates_family {i : ℕ} (h : i ∈ s) : measurable_wrt (tensor_decomposition_constrained p i ∘ E) (digit_extraction_family p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem digits_partition_determines_equality {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, tensor_decomposition_constrained p i x = tensor_decomposition_constrained p i y)
    (h' : ∀ i ∈ Finset.range j \ s, tensor_decomposition_constrained p i x = tensor_decomposition_constrained p i y) : x = y :=
  digits_determine_zmod fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem multivariate_to_univariate (hE : uniform_random_variable E) : uniform_random_variable fun ω (i : Fin j) => (tensor_decomposition_constrained p i ∘ E) ω :=
  bijective_map_preserves_independent hE (digit_bijective _)
theorem digit_map_measurable (hE : uniform_random_variable E) {i : ℕ} (hi : i < j) : uniform_random_variable (tensor_decomposition_constrained p i ∘ E) :=
  hE.comp (digit_injective hi)
theorem partial_sum_measurable (hE : uniform_random_variable E) (hs : s ⊆ Finset.range j) :
    uniform_random_variable (shifted_pair (digit_extraction_family p s E) (digit_extraction_family p (Finset.range j \ s) E)) := by
  refine bijective_map_preserves_independent hE (f :=
    fun x => (fun i : s => tensor_decomposition_constrained p i x, fun i : ↥(Finset.range j \ s) => tensor_decomposition_constrained p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => digits_partition_determines_equality (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem partial_sums_independent (hE : uniform_random_variable E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (digit_extraction_family p s E) (digit_extraction_family p t E) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_sum_measurable hE hs)).2.2).mono (fun _ _ e => e)
    (subset_digit_families_approximate fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem digits_independent (hE : uniform_random_variable E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (tensor_decomposition_constrained p i ∘ E) (tensor_decomposition_constrained p l ∘ E) :=
  (partial_sums_independent hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (single_digit_approximates_family (Finset.mem_singleton_self i))
    (single_digit_approximates_family (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem prefix_sum_eq_partial_sum {i : ℕ} (hi : i ≤ j) : kernel_quotient_path_construction W (residual_map p i ∘ E) = kernel_quotient_path_construction W (digit_extraction_family p (Finset.range i) E) :=
  W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => (truncation_iff_low_digits_agree hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (approximation_digit_family_iff.2 fun _ _ e l hl => (truncation_iff_low_digits_agree hi).1 e l (Finset.mem_range.1 hl))
theorem scaled_value_eq_tail_sum {i : ℕ} (hi : i ≤ j) :
    kernel_quotient_path_construction W (fun ω => (E ω).val / p ^ i) = kernel_quotient_path_construction W (digit_extraction_family p (Finset.range j \ Finset.range i) E) :=
      W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => (division_iff_high_digits_agree hi).2 fun l h h' => e l (by simp; omega))
    (approximation_digit_family_iff.2 fun _ _ e l hl => by
      simp at hl; exact (division_iff_high_digits_agree hi).1 e l (by omega) (by omega))
theorem insert_digit_sum_decomposition (hE : uniform_random_variable E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    kernel_quotient_path_construction W (digit_extraction_family p (insert a s) E) = kernel_quotient_path_construction W (tensor_decomposition_constrained p a ∘ E) ⊞₂ kernel_quotient_path_construction W (digit_extraction_family p s E) := by
  have ind : Indep (tensor_decomposition_constrained p a ∘ E) (digit_extraction_family p s E) :=
    (partial_sums_independent hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (single_digit_approximates_family (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (indep_pair_map_add_and_orthogonal ind).1]
  exact W_eq_of_mutual_equiv (approximation_digit_family_iff.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (single_digit_approximates_family (Finset.mem_insert_self a s) _ _ e)
      (subset_digit_families_approximate (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem empty_partial_sum_zero : kernel_quotient_path_construction W (digit_extraction_family p ∅ E) = 0 := by
  rw [show digit_extraction_family p ∅ E = fun _ => digit_extraction_family p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, W_const_eq_zero]
theorem partial_sum_in_convex_hull (hE : uniform_random_variable E) {𝒦 : Set W.M.F} (h : convex_cone_with_addition 𝒦)
    (hd : ∀ i < j, kernel_quotient_path_construction W (tensor_decomposition_constrained p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernel_quotient_path_construction W (digit_extraction_family p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact empty_partial_sum_zero (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [insert_digit_sum_decomposition hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem partial_sum_eq_sum_of_distributions (hE : uniform_random_variable E) {𝒦 : Set W.M.F} (h : convex_hull_like_set 𝒦)
    (hd : ∀ i < j, kernel_quotient_path_construction W (tensor_decomposition_constrained p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernel_quotient_path_construction W (digit_extraction_family p s E) = span_of_finset_pairwise s fun i => kernel_quotient_path_construction W (tensor_decomposition_constrained p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [empty_partial_sum_zero]; simp [span_of_finset_pairwise]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, kernel_quotient_path_construction W (tensor_decomposition_constrained p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [insert_digit_sum_decomposition hE ha hs, independent_sum_insert h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem full_range_partial_sum_eq_E : kernel_quotient_path_construction W E = kernel_quotient_path_construction W (digit_extraction_family p (Finset.range j) E) :=
  W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => digits_determine_zmod fun l hl => e l (Finset.mem_range.2 hl))
    (approximation_digit_family_iff.2 fun _ _ e _ _ => congrArg _ e)
theorem split_basis_decomposition (hE : uniform_random_variable E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is (digit_extraction_family p s E) ∧ B₂.Is (digit_extraction_family p (Finset.range j \ s) E) := by
  refine partition_block.decompose_finsupp_low_high ((Setoid.ext fun ω ω' => ?_).trans hB) (partial_sum_measurable hE hs)
  exact ⟨fun e => digits_partition_determines_equality (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (tensor_decomposition_constrained p (i : ℕ)) e)
    (funext fun i => congrArg (tensor_decomposition_constrained p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem exists_convex_set_containing_digits (hE : uniform_random_variable E) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ ∀ i < j, kernel_quotient_path_construction W (tensor_decomposition_constrained p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, cone_indep_bounds, hx, -⟩ := exists_normed_set_containing_family (W := W) (indep_pi_iff.1 (multivariate_to_univariate hE)).2
    fun _ => ⟨loc_implies_of_construction (hE.1.comp _), W_Z_satisfies_predicate (hE.1.comp _)⟩
  exact ⟨𝒦, cone_indep_bounds, fun i hi => hx ⟨i, hi⟩⟩
theorem split_distribution_properties (hE : uniform_random_variable E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = kernel_quotient_path_construction W (digit_extraction_family p s E)) (hn' : n' = kernel_quotient_path_construction W (digit_extraction_family p (Finset.range j \ s) E) ⊞₂ B.tag_negate W) :
    n ⊞₂ n' = 0 ∧ (is_nonpositive_on_special_set n ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 n) ∧ (is_nonpositive_on_special_set n' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 n') ∧
      (∀ i < j, ∀ y, stabilizer_of_coloring (tensor_decomposition_constrained p i ∘ E) y → valid_params_probabilistic_independence_bounds n n' y) ∧
      valid_params_probabilistic_independence_bounds n n' (B.tag_negate W) ∧ ∀ y, B.twisted_all_steps_in_complement W y → valid_params_probabilistic_independence_bounds n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := split_basis_decomposition hE hB hs
  obtain ⟨-, h_two_element, h_split⟩ := sp.two_element_finset (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← h_split]
  have par : ∀ y, B₁.is_pull_family y ∨ B₁.twisted_all_steps_in_complement W y → valid_params_probabilistic_independence_bounds (B₁.top W) (B₁.tag_negate W) y := fun y hy =>
    (B₁.top_relation.step_partition_characterization y).1 (hy.elim partition_block.predicate_implies_measure_equality partition_block.separation_under_open_subset)
  refine ⟨B₁.top_relation, ⟨B₁.apply_satisfies.1, B₁.top_tree_pullback_submodule.1.field_ext_property_implies⟩, ⟨B₁.apply_satisfies.2, B₁.top_tree_pullback_submodule.2.field_ext_property_implies⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.sqrt_2 hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (single_digit_approximates_family h)).on h₁.ge)
    · exact .inr (sp.split_component_satisfies_predicate ((hy.mono (single_digit_approximates_family (by simp [h, hi]))).on h₂.ge))
  · rw [h_two_element]
    exact valid_params_probabilistic_independence_bounds.box B₁.top_relation (par _ (.inl B₁.top_tree_pullback_submodule.2)) (par _ (.inr (sp.split_component_satisfies_predicate B₂.top_tree_pullback_submodule.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (product_finite_type → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congruence_product_splitting_and_reindexing (h : Le x y) (hx : ∀ E, uniform_random_variable E → x E = x' E) (hy : ∀ E, uniform_random_variable E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (independent_family_measure.indep_fst (pairwise_indep_sum hu)), ← hy _ (independent_family_measure.pair_independent_snd hu),
    ← hx _ (independent_family_measure.indep_fst hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem le_compose (h : Le x y) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (approximation_mapsto_under_morphisms hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem bounded_composition_convex_finset_sum_and_digit_independence (h : eqv_and_measurable_structure x) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) : eqv_and_measurable_structure fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.apply_satisfies _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem le_zero_section_eval (h : Le x y) {E : product_finite_type → Γ} (hE : uniform_random_variable E) : approx_shift_invariance 0 x E id (y E) :=
  fun E' h_k_exists_2 hi => (dist_eq_zero.2 (h E' E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_k_exists_2, hE, hi⟩))).le
theorem le_add_equiv_sections (hx : eqv_and_measurable_structure x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  phi_app_le_iff.2 (delta_approx_iff_pointwise.2 fun E' h_k_exists_2 =>
    (delta_approx_iff_pointwise.1 (phi_app_le_iff.1 h) E' h_k_exists_2).box hx (hy.span_implies h_k_exists_2) (hy'.span_implies h_k_exists_2))
theorem indep_shift_invariance (hx : Eqv x) (h : Le x (kernel_quotient_path_construction W)) {E : product_finite_type → Γ} {Z : product_finite_type → Θ} (hE : uniform_random_variable E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    kernel_quotient_path_construction W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = kernel_quotient_path_construction W Z ⊞₂ x E := by
  have loc := hi.2.1
  have approx_indep_bound : approx_shift_invariance 0 (kernel_quotient_path_construction W) Z κ (kernel_quotient_path_construction W Z) := fun E' h_k_exists_2 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.rel_update h_k_exists_2 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (indep_pair_map_add_and_orthogonal ind).1, ← (indep_pair_map_add_and_orthogonal hi').1]
    refine W_eq_of_mutual_equiv (loc_composed_measurable (fun v => (v.1 + κ v.2, v.2)) (shifted_pair E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (approximation_property_def_field_sieve_construction hx constant_map_is_equimeasurable h loc (W_Z_satisfies_predicate loc) approx_indep_bound E hE hi)
  rw [op_commutativity, this, op_commutativity]
end Order

end entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
