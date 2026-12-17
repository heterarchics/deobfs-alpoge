module

public import Proofs.convex_finsum_properties
public import Proofs.zmod_digit_extraction
public import Proofs.probabilistic_independence_bounds_6

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
open normed_smul_metric_space katet_metric_space

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem measurable_function_is_renaming (f : Γ → Δ) (Z : saturation_set → Γ) : measurable_wrt (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem array_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z (pair_height_add Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem Z_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z' (pair_height_add Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem bijective_map_preserves_independent {E : saturation_set → Γ} (h : proper_analytic_action_data E) {f : Γ → Δ} (hf : Function.Bijective f) : proper_analytic_action_data (f ∘ E) :=
  h.comp (equiv_is_measurable (Equiv.ofBijective f hf))
theorem approximation_mapsto_under_morphisms {E : saturation_set → Γ} {E' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : uniform_fiber_cardinality f) (hf' : uniform_fiber_cardinality f') : proper_analytic_action_data (pair_height_add (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u.comp hf, u'.comp hf', i.mono (measurable_function_is_renaming f E) (measurable_function_is_renaming f' E')⟩
theorem pairwise_indep_sum [AddCommGroup Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω + E' ω) E') := bijective_map_preserves_independent h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem exists_basis_x {E : saturation_set → Γ} (h : proper_analytic_action_data E) : ∃ B : partition_block, B.Is E :=
  (proper_analytic_action_data.dep_surjective_index h (integer_module_rank_bound Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def zmod_pow_equiv_digit_decomposition (s : Finset ℕ) {q : ℕ} (E : saturation_set → ZMod q) : saturation_set → s → ZMod p := fun ω i => distribution_concentration_property p i (E ω)
theorem digits_determine_zmod {x y : ZMod (p ^ j)} (h : ∀ i < j, distribution_concentration_property p i x = distribution_concentration_property p i y) : x = y :=
  (digit_bijective _).1 (funext fun i => h i i.2)
theorem truncation_iff_low_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    truncated_composition_in_kernel p i x = truncated_composition_in_kernel p i y ↔ ∀ l < i, distribution_concentration_property p l x = distribution_concentration_property p l y := by
  refine ⟨fun e l hl => ?_, fun h => digits_determine_zmod fun l hl => ?_⟩
  · rw [← digit_of_reduction hl hi x, e, digit_of_reduction hl hi y]
  · rw [digit_of_reduction hl hi, digit_of_reduction hl hi]; exact h l hl
theorem division_iff_high_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → distribution_concentration_property p l x = distribution_concentration_property p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [distribution_concentration_property, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (digits_determine_zmod fun m hm => ?_)
  simpa only [distribution_concentration_property, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem truncation_compatibility_convex_finset_sum_and_digit_independence_3 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    truncated_composition_in_kernel p j (divide_to_zmod_p_pow_j p n x) = divide_to_zmod_p_pow_j p j (truncated_composition_in_kernel p (j + 1) x) := digits_determine_zmod fun l hl => by
  rw [digit_of_reduction hl h, digit_shift, digit_shift, digit_of_reduction (by omega : l + 1 < j + 1) (by omega)]
variable {E : saturation_set → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem approximation_digit_family_iff {Γ : Type} {Z : saturation_set → Γ} : measurable_wrt (zmod_pow_equiv_digit_decomposition p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, distribution_concentration_property p i (E ω) = distribution_concentration_property p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem digit_family_approximates_sufficient {Γ : Type} {Z : saturation_set → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, distribution_concentration_property p i (E ω) = distribution_concentration_property p i (E ω')) → Z ω = Z ω') : measurable_wrt Z (zmod_pow_equiv_digit_decomposition p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem subset_digit_families_approximate (h : s ⊆ t) : measurable_wrt (zmod_pow_equiv_digit_decomposition p s E) (zmod_pow_equiv_digit_decomposition p t E) :=
  approximation_digit_family_iff.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem single_digit_approximates_family {i : ℕ} (h : i ∈ s) : measurable_wrt (distribution_concentration_property p i ∘ E) (zmod_pow_equiv_digit_decomposition p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem digits_partition_determines_equality {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, distribution_concentration_property p i x = distribution_concentration_property p i y)
    (h' : ∀ i ∈ Finset.range j \ s, distribution_concentration_property p i x = distribution_concentration_property p i y) : x = y :=
  digits_determine_zmod fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem multivariate_to_univariate (hE : proper_analytic_action_data E) : proper_analytic_action_data fun ω (i : Fin j) => (distribution_concentration_property p i ∘ E) ω :=
  bijective_map_preserves_independent hE (digit_bijective _)
theorem digit_preserves_equidistribution (hE : proper_analytic_action_data E) {i : ℕ} (hi : i < j) : proper_analytic_action_data (distribution_concentration_property p i ∘ E) :=
  hE.comp (digit_injective hi)
theorem partial_sum_measurable (hE : proper_analytic_action_data E) (hs : s ⊆ Finset.range j) :
    proper_analytic_action_data (pair_height_add (zmod_pow_equiv_digit_decomposition p s E) (zmod_pow_equiv_digit_decomposition p (Finset.range j \ s) E)) := by
  refine bijective_map_preserves_independent hE (f :=
    fun x => (fun i : s => distribution_concentration_property p i x, fun i : ↥(Finset.range j \ s) => distribution_concentration_property p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => digits_partition_determines_equality (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem partial_sums_independent (hE : proper_analytic_action_data E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (zmod_pow_equiv_digit_decomposition p s E) (zmod_pow_equiv_digit_decomposition p t E) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_sum_measurable hE hs)).2.2).mono (fun _ _ e => e)
    (subset_digit_families_approximate fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem digits_independent (hE : proper_analytic_action_data E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (distribution_concentration_property p i ∘ E) (distribution_concentration_property p l ∘ E) :=
  (partial_sums_independent hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (single_digit_approximates_family (Finset.mem_singleton_self i))
    (single_digit_approximates_family (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem prefix_sum_eq_partial_sum {i : ℕ} (hi : i ≤ j) : gamma_condition W (truncated_composition_in_kernel p i ∘ E) = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.range i) E) :=
  W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => (truncation_iff_low_digits_agree hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (approximation_digit_family_iff.2 fun _ _ e l hl => (truncation_iff_low_digits_agree hi).1 e l (Finset.mem_range.1 hl))
theorem scaled_value_eq_tail_sum {i : ℕ} (hi : i ≤ j) :
    gamma_condition W (fun ω => (E ω).val / p ^ i) = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.range j \ Finset.range i) E) :=
      W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => (division_iff_high_digits_agree hi).2 fun l h h' => e l (by simp; omega))
    (approximation_digit_family_iff.2 fun _ _ e l hl => by
      simp at hl; exact (division_iff_high_digits_agree hi).1 e l (by omega) (by omega))
theorem insert_digit_sum_decomposition (hE : proper_analytic_action_data E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    gamma_condition W (zmod_pow_equiv_digit_decomposition p (insert a s) E) = gamma_condition W (distribution_concentration_property p a ∘ E) ⊞₂ gamma_condition W (zmod_pow_equiv_digit_decomposition p s E) := by
  have ind : Indep (distribution_concentration_property p a ∘ E) (zmod_pow_equiv_digit_decomposition p s E) :=
    (partial_sums_independent hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (single_digit_approximates_family (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (indep_pair_map_add_and_orthogonal ind).1]
  exact W_eq_of_mutual_equiv (approximation_digit_family_iff.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (single_digit_approximates_family (Finset.mem_insert_self a s) _ _ e)
      (subset_digit_families_approximate (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem empty_partial_sum_zero : gamma_condition W (zmod_pow_equiv_digit_decomposition p ∅ E) = 0 := by
  rw [show zmod_pow_equiv_digit_decomposition p ∅ E = fun _ => zmod_pow_equiv_digit_decomposition p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, W_const_eq_zero]
theorem partial_sum_in_convex_hull (hE : proper_analytic_action_data E) {𝒦 : Set W.M.F} (h : convex_cone_with_addition 𝒦)
    (hd : ∀ i < j, gamma_condition W (distribution_concentration_property p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : gamma_condition W (zmod_pow_equiv_digit_decomposition p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact empty_partial_sum_zero (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [insert_digit_sum_decomposition hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem partial_sum_eq_sum_of_distributions (hE : proper_analytic_action_data E) {𝒦 : Set W.M.F} (h : convex_hull_like_set 𝒦)
    (hd : ∀ i < j, gamma_condition W (distribution_concentration_property p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : gamma_condition W (zmod_pow_equiv_digit_decomposition p s E) = span_of_finset_pairwise s fun i => gamma_condition W (distribution_concentration_property p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [empty_partial_sum_zero]; simp [span_of_finset_pairwise]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, gamma_condition W (distribution_concentration_property p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [insert_digit_sum_decomposition hE ha hs, weighted_avg_insert_decompose h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem full_range_partial_sum_eq_E : gamma_condition W E = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.range j) E) :=
  W_eq_of_mutual_equiv (digit_family_approximates_sufficient fun _ _ e => digits_determine_zmod fun l hl => e l (Finset.mem_range.2 hl))
    (approximation_digit_family_iff.2 fun _ _ e _ _ => congrArg _ e)
theorem split_basis_decomposition (hE : proper_analytic_action_data E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is (zmod_pow_equiv_digit_decomposition p s E) ∧ B₂.Is (zmod_pow_equiv_digit_decomposition p (Finset.range j \ s) E) := by
  refine partition_block.splitting_lemma_surjective_hom ((Setoid.ext fun ω ω' => ?_).trans hB) (partial_sum_measurable hE hs)
  exact ⟨fun e => digits_partition_determines_equality (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (distribution_concentration_property p (i : ℕ)) e)
    (funext fun i => congrArg (distribution_concentration_property p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem exists_convex_set_containing_digits (hE : proper_analytic_action_data E) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ ∀ i < j, gamma_condition W (distribution_concentration_property p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, cone_indep_bounds, hx, -⟩ := exists_normed_set_containing_family (W := W) (indep_pi_iff.1 (multivariate_to_univariate hE)).2
    fun _ => ⟨loc_implies_of_construction (hE.1.comp _), W_Z_satisfies_predicate (hE.1.comp _)⟩
  exact ⟨𝒦, cone_indep_bounds, fun i hi => hx ⟨i, hi⟩⟩
theorem split_distribution_properties (hE : proper_analytic_action_data E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = gamma_condition W (zmod_pow_equiv_digit_decomposition p s E)) (hn' : n' = gamma_condition W (zmod_pow_equiv_digit_decomposition p (Finset.range j \ s) E) ⊞₂ B.neg_2 W) :
    n ⊞₂ n' = 0 ∧ (is_nonpositive_on_special_set n ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 n) ∧ (is_nonpositive_on_special_set n' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 n') ∧
      (∀ i < j, ∀ y, stabilizer_of_coloring (distribution_concentration_property p i ∘ E) y → valid_params_probabilistic_independence_bounds n n' y) ∧
      valid_params_probabilistic_independence_bounds n n' (B.neg_2 W) ∧ ∀ y, B.bounded_prime_predicate W y → valid_params_probabilistic_independence_bounds n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := split_basis_decomposition hE hB hs
  obtain ⟨-, h_two_element, h_split⟩ := sp.two_element_finset (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← h_split]
  have par : ∀ y, B₁.is_pull_family y ∨ B₁.bounded_prime_predicate W y → valid_params_probabilistic_independence_bounds (B₁.top W) (B₁.neg_2 W) y := fun y hy =>
    (B₁.weight_inverse_exists.bilinear_form_tau_equivalence y).1 (hy.elim partition_block.predicate_implies_measure_equality partition_block.implies_block_move_decomposition)
  refine ⟨B₁.weight_inverse_exists, ⟨B₁.valid_implies_well_formed.1, B₁.top_tree_pullback_submodule.1.field_ext_property_implies⟩, ⟨B₁.valid_implies_well_formed.2, B₁.top_tree_pullback_submodule.2.field_ext_property_implies⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.identity_lift_in_equivalence_class hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (single_digit_approximates_family h)).on h₁.ge)
    · exact .inr (sp.split_component_satisfies_predicate ((hy.mono (single_digit_approximates_family (by simp [h, hi]))).on h₂.ge))
  · rw [h_two_element]
    exact valid_params_probabilistic_independence_bounds.box B₁.weight_inverse_exists (par _ (.inl B₁.top_tree_pullback_submodule.2)) (par _ (.inr (sp.split_component_satisfies_predicate B₂.top_tree_pullback_submodule.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (saturation_set → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_respects_pointwise_eq (h : Le x y) (hx : ∀ E, proper_analytic_action_data E → x E = x' E) (hy : ∀ E, proper_analytic_action_data E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (independent_family_measure.joint_valid_implies_component_valid (pairwise_indep_sum hu)), ← hy _ (independent_family_measure.pairwise_indep_proj_right hu),
    ← hx _ (independent_family_measure.joint_valid_implies_component_valid hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem le_preserved_under_additive_map (h : Le x y) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (approximation_mapsto_under_morphisms hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem bounded_composition_convex_finset_sum_and_digit_independence (h : eqv_and_measurable_structure x) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) : eqv_and_measurable_structure fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.valid_implies_well_formed _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem le_zero_section_eval (h : Le x y) {E : saturation_set → Γ} (hE : proper_analytic_action_data E) : approx_shift_invariance 0 x E id (y E) :=
  fun E' h_k_exists_3 hi => (dist_eq_zero.2 (h E' E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_k_exists_3, hE, hi⟩))).le
theorem le_add_equiv_sections (hx : eqv_and_measurable_structure x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  iff_not_succ.2 (delta_approx_iff_pointwise.2 fun E' h_k_exists_3 =>
    (delta_approx_iff_pointwise.1 (iff_not_succ.1 h) E' h_k_exists_3).box hx (hy.span_implies h_k_exists_3) (hy'.span_implies h_k_exists_3))
theorem indep_shift_invariance (hx : Eqv x) (h : Le x (gamma_condition W)) {E : saturation_set → Γ} {Z : saturation_set → Θ} (hE : proper_analytic_action_data E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    gamma_condition W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = gamma_condition W Z ⊞₂ x E := by
  have loc := hi.2.1
  have approx_indep_bound : approx_shift_invariance 0 (gamma_condition W) Z κ (gamma_condition W Z) := fun E' h_k_exists_3 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.apply_equiv_x h_k_exists_3 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (indep_pair_map_add_and_orthogonal ind).1, ← (indep_pair_map_add_and_orthogonal hi').1]
    refine W_eq_of_mutual_equiv (measurable_function_is_renaming (fun v => (v.1 + κ v.2, v.2)) (pair_height_add E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (structure_morphism_data hx constant_map_is_equimeasurable h loc (W_Z_satisfies_predicate loc) approx_indep_bound E hE hi)
  rw [op_commutativity, this, op_commutativity]
end Order

end entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
