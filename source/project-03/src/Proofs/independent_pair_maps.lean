module

public import Proofs.convex_finset_midpoint_sum
public import Proofs.zmod_p_adic_arithmetic
public import Proofs.approximate_independence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
open normed_smul_metric_space katet_metric_space

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem relation_composition_right (f : Γ → Δ) (Z : product_finite_type → Γ) : measurable_wrt (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem relation_left_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem relation_right_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem bijective_image_preserves_property {E : product_finite_type → Γ} (h : uniform_random_variable E) {f : Γ → Δ} (hf : Function.Bijective f) : uniform_random_variable (f ∘ E) :=
  h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective f hf))
theorem independent_pair_map_preservation {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : uniform_fiber_cardinality f) (hf' : uniform_fiber_cardinality f') : uniform_random_variable (computable_pair_computable_function_closure_5_2 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨u.comp hf, u'.comp hf', ind.mono (relation_composition_right f E) (relation_composition_right f' E')⟩
theorem pointwise_sum_is_sum_free [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  let ⟨v, iterated_covering_nonvanishing⟩ := ind.eval_succ_poly u fun c => Equiv.addRight c
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨v, u', iterated_covering_nonvanishing⟩
theorem indep_exists_basis {E : product_finite_type → Γ} (h : uniform_random_variable E) : ∃ B : partition_block, B.Is E :=
  let ⟨_, _, ind⟩ := exists_independent_surjective Unit h.1
  (h.indep_exists_block ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def digit_extraction_map (s : Finset ℕ) {q : ℕ} (E : product_finite_type → ZMod q) : product_finite_type → s → ZMod p := fun ω i => zmod_digit_extraction p i (E ω)

theorem digit_determines_zmod_element {x y : ZMod (p ^ j)} (h : ∀ i < j, zmod_digit_extraction p i x = zmod_digit_extraction p i y) : x = y :=
  (digit_decomposition_bijective j).1 (funext fun i => h i i.2)
theorem truncation_iff_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    lift_to_residue_field p i x = lift_to_residue_field p i y ↔ ∀ l < i, zmod_digit_extraction p l x = zmod_digit_extraction p l y :=
  ⟨fun e l hl => by rw [← digit_invariant_under_lift hl hi, e, digit_invariant_under_lift hl hi],
    fun e => digit_determines_zmod_element fun l hl => by rw [digit_invariant_under_lift hl hi, digit_invariant_under_lift hl hi, e l hl]⟩
theorem division_truncation_iff_high_digits_agree {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → zmod_digit_extraction p l x = zmod_digit_extraction p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), zmod_digit_extraction p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [zmod_digit_extraction, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (digit_determines_zmod_element fun l hl => ?_)
    rw [zmod_digit_extraction, zmod_digit_extraction, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem truncation_compatibility_convex_finset_sum_and_digit_independence_2 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    lift_to_residue_field p j (zmod_divide_by_p p n x) = zmod_divide_by_p p j (lift_to_residue_field p (j + 1) x) := digit_determines_zmod_element fun i hi => by
  rw [digit_invariant_under_lift hi h, digit_shift_by_carry, digit_shift_by_carry, digit_invariant_under_lift (by omega) (by omega)]

variable {E : product_finite_type → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem injective_on_digits_iff_digit_agreement {Γ : Type} {Z : product_finite_type → Γ} : measurable_wrt (digit_extraction_map p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, zmod_digit_extraction p i (E ω) = zmod_digit_extraction p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem digit_agreement_implies_injective_on {Γ : Type} {Z : product_finite_type → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, zmod_digit_extraction p i (E ω) = zmod_digit_extraction p i (E ω')) → Z ω = Z ω') : measurable_wrt Z (digit_extraction_map p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem digit_sum_subset_monotone (h : s ⊆ t) : measurable_wrt (digit_extraction_map p s E) (digit_extraction_map p t E) :=
  digit_agreement_implies_injective_on fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem digit_sum_single_index_le_total {i : ℕ} (h : i ∈ s) : measurable_wrt (zmod_digit_extraction p i ∘ E) (digit_extraction_map p s E) := digit_agreement_implies_injective_on fun _ _ e => e i h

theorem multivariate_unit_transfer (hE : uniform_random_variable E) : uniform_random_variable fun ω (i : Fin j) => (zmod_digit_extraction p i ∘ E) ω := bijective_image_preserves_property hE (digit_decomposition_bijective j)
theorem independence_coeff_preserved (hE : uniform_random_variable E) {i : ℕ} (hi : i < j) : uniform_random_variable (zmod_digit_extraction p i ∘ E) := hE.comp (digit_map_injective hi)
theorem digit_sum_split_measurable (hE : uniform_random_variable E) (hs : s ⊆ Finset.range j) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (digit_extraction_map p s E) (digit_extraction_map p (Finset.range j \ s) E)) := by
  refine bijective_image_preserves_property hE (f := fun x => (fun i : s => zmod_digit_extraction p i x, fun i : ↥(Finset.range j \ s) => zmod_digit_extraction p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => digit_determines_zmod_element fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem digit_sums_independent_disjoint (hE : uniform_random_variable E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (digit_extraction_map p s E) (digit_extraction_map p t E) :=
  (indep_pair_iff_probabilistic_independence_bounds_2.1 (digit_sum_split_measurable hE hs)).2.2.mono (fun _ _ e => e) (digit_sum_subset_monotone (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem distinct_digits_independent (hE : uniform_random_variable E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (zmod_digit_extraction p i ∘ E) (zmod_digit_extraction p l ∘ E) :=
  (digit_sums_independent_disjoint hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (digit_sum_single_index_le_total (by simp))
    (digit_sum_single_index_le_total (by simp))

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem truncated_value_equals_digit_sum_range {i : ℕ} (hi : i ≤ j) : kernel_quotient_path_construction W (lift_to_residue_field p i ∘ E) = kernel_quotient_path_construction W (digit_extraction_map p (Finset.range i) E) :=
  invariant_under_mutual_refinement (digit_agreement_implies_injective_on fun _ _ e => (truncation_iff_digits_agree hi).2 (by simpa using e))
    (injective_on_digits_iff_digit_agreement.2 fun _ _ e => by simpa using (truncation_iff_digits_agree hi).1 e)
theorem quotient_equals_digit_sum_complement {i : ℕ} (hi : i ≤ j) :
    kernel_quotient_path_construction W (fun ω => (E ω).val / p ^ i) = kernel_quotient_path_construction W (digit_extraction_map p (Finset.range j \ Finset.range i) E) :=
  invariant_under_mutual_refinement (digit_agreement_implies_injective_on fun _ _ e => (division_truncation_iff_high_digits_agree hi).2 fun l h h' => e l (by simp [h, h']))
    (injective_on_digits_iff_digit_agreement.2 fun _ _ e l hl => (division_truncation_iff_high_digits_agree hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem digit_sum_insert_convolution (hE : uniform_random_variable E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    kernel_quotient_path_construction W (digit_extraction_map p (insert a s) E) = kernel_quotient_path_construction W (zmod_digit_extraction p a ∘ E) ⊞₂ kernel_quotient_path_construction W (digit_extraction_map p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (digit_sums_independent_disjoint hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (digit_sum_single_index_le_total (i := a) (by simp))
    fun _ _ e => e
  rw [← (independent_gaussian_additivity ind).1]
  refine invariant_under_mutual_refinement (injective_on_digits_iff_digit_agreement.2 fun _ _ e i hi => ?_) (digit_agreement_implies_injective_on fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem digit_sum_empty_is_zero : kernel_quotient_path_construction W (digit_extraction_map p ∅ E) = 0 := by
  rw [← gaussian_measure_constant_zero (W := W) ()]
  exact invariant_under_mutual_refinement (injective_on_digits_iff_digit_agreement.2 (by simp)) fun _ _ _ => rfl
theorem digit_sum_in_convex_hull (hE : uniform_random_variable E) {𝒦 : Set W.M.F} (h : cone_structure_probabilistic_independence_bounds 𝒦) (hd : ∀ i < j, kernel_quotient_path_construction W (zmod_digit_extraction p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernel_quotient_path_construction W (digit_extraction_map p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact digit_sum_empty_is_zero (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [digit_sum_insert_convolution hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem digit_sum_as_product_measure (hE : uniform_random_variable E) {𝒦 : Set W.M.F} (h : convex_hull_like_set 𝒦) (hd : ∀ i < j, kernel_quotient_path_construction W (zmod_digit_extraction p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernel_quotient_path_construction W (digit_extraction_map p s E) = box_finset_sum s fun i => kernel_quotient_path_construction W (zmod_digit_extraction p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact digit_sum_empty_is_zero.trans (finsum_empty_is_zero _).symm
  | insert a s ha ih =>
    rw [digit_sum_insert_convolution hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      finset_barycenter_insert h ha fun i hi => hd i (by simpa using hs hi)]
theorem full_digit_sum_equals_E : kernel_quotient_path_construction W E = kernel_quotient_path_construction W (digit_extraction_map p (Finset.range j) E) := by
  rw [← truncated_value_equals_digit_sum_range le_rfl]
  exact congrArg _ (funext fun ω => (cast_zmod_refl _).symm)
theorem basis_split_by_subset (hE : uniform_random_variable E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is (digit_extraction_map p s E) ∧ B₂.Is (digit_extraction_map p (Finset.range j \ s) E) := by
  refine partition_block.exists_of_x ?_ (digit_sum_split_measurable hE hs)
  rw [partition_block.Is, ← hB]
  refine le_antisymm (kernel_monotone_under_refinement fun _ _ e => digit_determines_zmod_element fun i hi => ?_) (kernel_monotone_under_refinement fun _ _ e =>
    Prod.ext (funext fun i => congrArg (zmod_digit_extraction p i) e) (funext fun i => congrArg (zmod_digit_extraction p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem exists_product_closed_set_for_digits (hE : uniform_random_variable E) : ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ ∀ i < j, kernel_quotient_path_construction W (zmod_digit_extraction p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := exists_convex_set_containing_family (indep_pi_family_iff.1 (multivariate_unit_transfer hE)).2 (x := fun i : Fin j => kernel_quotient_path_construction W (zmod_digit_extraction p i ∘ E))
    fun i => ⟨loc_implies_of_map (independence_coeff_preserved hE i.2).1, satisfies_probabilistic_independence_bounds_2 (independence_coeff_preserved hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem partition_sum_decomposition_convex_finset_sum_and_digit_independence (hE : uniform_random_variable E) {B : partition_block} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = kernel_quotient_path_construction W (digit_extraction_map p s E)) (hn' : n' = kernel_quotient_path_construction W (digit_extraction_map p (Finset.range j \ s) E) ⊞₂ B.int_neg_primrec W) :
    n ⊞₂ n' = 0 ∧ (is_nonpositive_on_special_set n ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 n) ∧ (is_nonpositive_on_special_set n' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 n') ∧ (∀ i < j, ∀ y, stabilizer_of_fixed_point (zmod_digit_extraction p i ∘ E) y → sieve_parameter_conditions n n' y) ∧
      sieve_parameter_conditions n n' (B.int_neg_primrec W) ∧ ∀ y, B.twisted_all_steps_in_complement W y → sieve_parameter_conditions n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := basis_split_by_subset hE hB hs
  obtain ⟨-, neg, h_split⟩ := split.two_element_finset (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← h_split] at hn'
  subst hn hn'
  have order_bound : ∀ y : W.M.F, B₁.is_pull_family y → sieve_parameter_conditions (B₁.top W) (B₁.int_neg_primrec W) y := fun y hy =>
    (B₁.H_dominates_image.step_decomposition_iff y).1 (partition_block.implies_top_relation hy)
  have h_twisted_steps_2 : ∀ y : W.M.F, B₁.twisted_all_steps_in_complement W y → sieve_parameter_conditions (B₁.top W) (B₁.int_neg_primrec W) y := fun y hy =>
    (B₁.H_dominates_image.step_decomposition_iff y).1 (partition_block.transform_vanishes_when_s_zero hy)
  refine ⟨B₁.H_dominates_image, ⟨B₁.phi_satisfies_property.1, B₁.top_and.1.fixes_implies_periodic⟩, ⟨B₁.phi_satisfies_property.2, B₁.top_and.2.fixes_implies_periodic⟩, fun i hi y hy => ?_, ?_,
    fun y hy => h_twisted_steps_2 y (split.sqrt_2 hy)⟩
  · by_cases h : i ∈ s
    · exact order_bound y ((hy.mono (digit_sum_single_index_le_total h)).on h₁.ge)
    · exact h_twisted_steps_2 y (split.relation_from_second_component ((hy.mono (digit_sum_single_index_le_total (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact sieve_parameter_conditions.box B₁.H_dominates_image (order_bound _ B₁.top_and.2) (h_twisted_steps_2 _ (split.relation_from_second_component B₂.top_and.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (product_finite_type → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_respects_pointwise_eq (h : Le x y) (hx : ∀ E, uniform_random_variable E → x E = x' E) (hy : ∀ E, uniform_random_variable E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
    rw [← hx _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem le_composition_additive (h : Le x y) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (independent_pair_map_preservation hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem bounded_composition_convex_finset_sum_and_digit_independence (h : eqv_and_measurable_structure x) {f : Δ → Γ} (hf : uniform_fiber_cardinality f) : eqv_and_measurable_structure fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.phi_satisfies_property _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem le_implies_pointwise_bound (h : Le x y) {E : product_finite_type → Γ} (hE : uniform_random_variable E) : approximate_independence_bound 0 x E id (y E) :=
  approx_iff_eventwise.1 (instance_size_le_iff.1 h) E hE
theorem le_add_equivalent (hx : eqv_and_measurable_structure x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  instance_size_le_iff.2 (approx_iff_eventwise.2 fun _ hE => (le_implies_pointwise_bound h hE).box hx (hy.holds_operator_norm_indicator_properties hE) (hy'.holds_operator_norm_indicator_properties hE))
theorem independent_shift_invariance (hx : Eqv x) (h : Le x (kernel_quotient_path_construction W)) {E : product_finite_type → Γ} {Z : product_finite_type → Θ} (hE : uniform_random_variable E) (hi : Indep E Z) (κ : Θ → Γ) :
    kernel_quotient_path_construction W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = kernel_quotient_path_construction W Z ⊞₂ x E := by
  have := equiv_independent_smoothing_identity hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, add2_comm, add2_comm (x E)] at this
end Order

end entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
