module

public import Proofs.bounded_approximation_arrays_2
public import Proofs.discrepancy_monotonicity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def product_evaluation_over_places (V : Val) (φ : @circuit_element V) (u : @height_bound_number_field V → polynomial_function l) : valuation_and_derivative_properties := ∏ p, @circuit_element.ev V φ fun r => u r p

def module_satisfies_condition_at_valuation (𝓜 : decision_tree_structure l) (V : Val) : Prop := ∀ φ : @circuit_element V, 𝓜.augmented_predicate (@height_bound_number_field V) (product_evaluation_over_places V φ)

lemma forcing_reindex_with_offset {𝓜 : decision_tree_structure l} {f : (Λ → polynomial_function l) → valuation_and_derivative_properties} (h : 𝓜.augmented_predicate Λ f) (r : Λ → Option Λ')
    (t : Λ → bool_vec l) :
    𝓜.augmented_predicate Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma base_forced_at_index (𝓜 : decision_tree_structure l) (k : 𝓜.bool_prod_fin_succ2) : 𝓜.augmented_predicate (𝓜.height_bound_number_field k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma valuation_formula_forced (V : Val) (φ : @circuit_element V) : @matrix_transform_vanishing V _ l (2 ^ l) (product_evaluation_over_places V φ) := by
  letI := V
  refine ⟨Empty, bool_vec l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [product_evaluation_over_places]

lemma module_satisfies_condition_at_valuation.iterate_reduction {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.augmented_predicate Λ fun a => of_submodule (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert forcing_reindex_with_offset (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [product_evaluation_over_places, circuit_element.ev, Sum.elim_inl, ← indicator_prod_eq_forall]
  congr 1
  funext p
  split_ifs <;> simp_all

def bounded_module_condition_bounded_approximation_arrays (𝓜 : decision_tree_structure l) (D deg_lex_monomial_order i : ℕ) (Λ : Type) (f : (Λ → polynomial_function l) → valuation_and_derivative_properties) : Prop :=
  (f = 1 ∨ 𝓜.augmented_predicate Λ f) ∧ (∀ a, support_in_range 0 i (f a)) ∧ ∀ a, norm_from_origin D (f a) ≤ 2 ^ deg_lex_monomial_order

section
variable {𝓜 : decision_tree_structure l} {D deg_lex_monomial_order i : ℕ} {V : Val}
lemma bounded_module_condition_bounded_approximation_arrays.reindex_2 {f : (Λ → polynomial_function l) → valuation_and_derivative_properties} (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ f) (r : Λ → Option Λ') :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using forcing_reindex_with_offset h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma bounded_module_condition_bounded_approximation_arrays.property_weighted_restriction {f : (Λ → polynomial_function l) → valuation_and_derivative_properties} (h : f = 1 ∨ 𝓜.augmented_predicate Λ f) (hs : ∀ a, is_sign_type_value (f a)) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ f :=
  ⟨h, fun a => (hs a).bounded_complexity_in_range, fun a => (hs a).ball_bounds.trans (one_le_pow₀ one_le_two)⟩
lemma bounded_module_condition_bounded_approximation_arrays.stab_one : bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ 1 := .property_weighted_restriction (.inl rfl) fun _ => is_sign_type_value.stab_one
lemma bounded_module_condition_bounded_approximation_arrays.eq (h : module_satisfies_condition_at_valuation 𝓜 V) (j k : Λ) : bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ fun a => of_submodule (a j = a k) :=
  .property_weighted_restriction (.inr (by simpa [← funext_iff] using h.iterate_reduction (· = ·) (some j) (some k))) fun _ => .of_submodule _
lemma bounded_module_condition_bounded_approximation_arrays.c_of_sub_eval (h : module_satisfies_condition_at_valuation 𝓜 V) (c : valuation_and_derivative_properties) (hc : c = 0 ∨ c = 1) : bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .property_weighted_restriction (.inr (by simpa using h.iterate_reduction (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact bounded_module_condition_bounded_approximation_arrays.stab_one
lemma bounded_module_condition_bounded_approximation_arrays.mono {i'} {f : (Λ → polynomial_function l) → valuation_and_derivative_properties} (e : i ≤ i') (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ f) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma bounded_module_condition_bounded_approximation_arrays.bool_case_object (h : module_satisfies_condition_at_valuation 𝓜 V) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D 0 i) (hm : 2 * 2 ^ l ≤ deg_lex_monomial_order) (φ : @circuit_element V)
    (r : @height_bound_number_field V → Λ) (t : @height_bound_number_field V → bool_vec l) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order i Λ fun a => product_evaluation_over_places V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using forcing_reindex_with_offset (h φ) (some ∘ r) t),
    fun a => expressible_by_small_circuit.bounded_complexity_in_range (valuation_formula_forced V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (expressible_by_small_circuit.ball_bounds (valuation_formula_forced V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_function_space_bound_bounded_approximation_arrays_3 : card (polynomial_function l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev make_model_from_predicate {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (D deg_lex_monomial_order : ℕ) : filter_family_structure where
  W := polynomial_function l
  augmented_predicate := bounded_module_condition_bounded_approximation_arrays 𝓜 D deg_lex_monomial_order
  reindex_2 := bounded_module_condition_bounded_approximation_arrays.reindex_2
  eq := bounded_module_condition_bounded_approximation_arrays.eq h
  c_of_sub_eval := bounded_module_condition_bounded_approximation_arrays.c_of_sub_eval h
  mono := bounded_module_condition_bounded_approximation_arrays.mono
  D := D
  deg_lex_monomial_order := deg_lex_monomial_order
  lw := 2 ^ l
  bounded_complexity_in_range h := h.2.1
  norm_from_origin h := h.2.2
  card := card_function_space_bound_bounded_approximation_arrays_3

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev index_type_bounded_approximation_arrays (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × optional_bool × H
def transfer_structure_congruence (H G : Type) [Fintype H] (β ld : ℕ) : index_type_bounded_approximation_arrays H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (side_count k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld k.2.1)
instance : ∀ k, Fintype (transfer_structure_congruence H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def fiber_evaluation (A : assignment_family (polynomial_function l)) (B : H → group_assignment_family (polynomial_function l) H G β ld) : ∀ k, (transfer_structure_congruence H G β ld k → polynomial_function l) → valuation_and_derivative_properties
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_domain_bound (k : index_type_bounded_approximation_arrays H) :
    card (transfer_structure_congruence H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, side_count a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (side_count k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : group_side_count (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [group_side_count]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def model_from_valuation_and_family (V : Val) {J : Type} [Fintype J] (A : J → assignment_family (polynomial_function l)) (B : J → H → group_assignment_family (polynomial_function l) H G β ld) :
    decision_tree_structure l where
  bool_prod_fin_succ2 := @circuit_element V ⊕ J × index_type_bounded_approximation_arrays H
  height_bound_number_field := Sum.elim (fun _ => @height_bound_number_field V) fun k => transfer_structure_congruence H G β ld k.2
  alpha_plus_three_le_two_pow_i_two := fun
    | .inl _ => inferInstanceAs (Fintype (@height_bound_number_field V))
    | .inr k => inferInstanceAs (Fintype (transfer_structure_congruence H G β ld k.2))
  base := fun | .inl φ => product_evaluation_over_places V φ | .inr k => fiber_evaluation (A k.1) (B k.1) k.2
end

theorem exists_bounded_assignment {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vector_entries_in_subring V : Val} {D i₀ s m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hD : 0 < D) (hle : vector_entries_in_subring.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @exists_bounded_array V D j p l s ∧ @exists_group_bounded_array V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : decision_tree_structure l) (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring), card 𝓜.bool_prod_fin_succ2 ≤ card (@circuit_element vector_entries_in_subring) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.height_bound_number_field k) ≤ vector_entries_in_subring.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @matrix_transform_vanishing V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        local_satisfiability (make_model_from_predicate h D' (2 * s)) p j ∧ group_local_satisfiability (make_model_from_predicate h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 etale_lifting_3 using hR
  let 𝓜 := model_from_valuation_and_family vector_entries_in_subring A B
  have h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring := fun φ => base_forced_at_index 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : index_type_bounded_approximation_arrays H),
      (∀ a, support_in_range (i₀ + j) (i₀ + j + 1) (fiber_evaluation (A j) (B j) k a) ∧
        norm_from_origin D (fiber_evaluation (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      bounded_module_condition_bounded_approximation_arrays 𝓜 D' (2 * s) (i₀ + j + 1) _ (fiber_evaluation (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (base_forced_at_index 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (discrepancy_monotone_in_D hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@circuit_element vector_entries_in_subring ⊕ Fin m × index_type_bounded_approximation_arrays H) ≤ _
    simp [optional_bool, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vector_entries_in_subring.a) ≤ _
      simp
      omega
    · exact (card_domain_bound k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (expressible_by_small_circuit.lift' hle (valuation_formula_forced vector_entries_in_subring φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (etale_lifting_3 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, h_cont_diff_local_inverse, h_cont_diff_at⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (h_cont_diff_local_inverse x).mono_order hD hD', h_cont_diff_at⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).mono_order hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (etale_lifting_3 j q st v).2⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
