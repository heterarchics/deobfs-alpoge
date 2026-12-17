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

def product_evaluation_over_places (V : Val) (φ : @circuit_element V) (u : @is_compatible_galois_descent_and_valuation_bounds V → boolean_formula l) : p_adic_condition := ∏ p, @circuit_element.ev V φ fun r => u r p

def module_satisfies_condition_at_valuation (𝓜 : decision_tree_structure l) (V : Val) : Prop := ∀ φ : @circuit_element V, 𝓜.shift_le_x (@is_compatible_galois_descent_and_valuation_bounds V) (product_evaluation_over_places V φ)

lemma forcing_reindex_with_offset {𝓜 : decision_tree_structure l} {f : (Λ → boolean_formula l) → p_adic_condition} (h : 𝓜.shift_le_x Λ f) (r : Λ → Option Λ')
    (t : Λ → bool_vec l) :
    𝓜.shift_le_x Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma base_forced_at_index (𝓜 : decision_tree_structure l) (k : 𝓜.decomposition_data_weight_decomposition_proximity) : 𝓜.shift_le_x (𝓜.is_compatible_galois_descent_and_valuation_bounds k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma valuation_formula_forced (V : Val) (φ : @circuit_element V) : @matrix_transform_vanishing V _ l (2 ^ l) (product_evaluation_over_places V φ) := by
  letI := V
  refine ⟨Empty, bool_vec l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [product_evaluation_over_places]

lemma module_satisfies_condition_at_valuation.iterate_R_ge_two {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.shift_le_x Λ fun a => lift_equiv (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert forcing_reindex_with_offset (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [product_evaluation_over_places, circuit_element.ev, Sum.elim_inl, ← indicator_prod_eq_forall]
  congr 1
  funext p
  split_ifs <;> simp_all

def bounded_module_condition_bounded_approximation_arrays (𝓜 : decision_tree_structure l) (D monomial_to_poly i : ℕ) (Λ : Type) (f : (Λ → boolean_formula l) → p_adic_condition) : Prop :=
  (f = 1 ∨ 𝓜.shift_le_x Λ f) ∧ (∀ a, central_idempotent_structure 0 i (f a)) ∧ ∀ a, p_adic_norm_formula D (f a) ≤ 2 ^ monomial_to_poly

section
variable {𝓜 : decision_tree_structure l} {D monomial_to_poly i : ℕ} {V : Val}
lemma bounded_module_condition_bounded_approximation_arrays.project_all {f : (Λ → boolean_formula l) → p_adic_condition} (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ f) (r : Λ → Option Λ') :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using forcing_reindex_with_offset h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma bounded_module_condition_bounded_approximation_arrays.property_weighted_restriction {f : (Λ → boolean_formula l) → p_adic_condition} (h : f = 1 ∨ 𝓜.shift_le_x Λ f) (hs : ∀ a, is_sign_type_value (f a)) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ f :=
  ⟨h, fun a => (hs a).term_soudpy, fun a => (hs a).ball_bounds.trans (one_le_pow₀ one_le_two)⟩
lemma bounded_module_condition_bounded_approximation_arrays.one_2 : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ 1 := .property_weighted_restriction (.inl rfl) fun _ => is_sign_type_value.one_2
lemma bounded_module_condition_bounded_approximation_arrays.eq (h : module_satisfies_condition_at_valuation 𝓜 V) (j k : Λ) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ fun a => lift_equiv (a j = a k) :=
  .property_weighted_restriction (.inr (by simpa [← funext_iff] using h.iterate_R_ge_two (· = ·) (some j) (some k))) fun _ => .lift_equiv _
lemma bounded_module_condition_bounded_approximation_arrays.ring_hom_agreement_on_vanishing_elements (h : module_satisfies_condition_at_valuation 𝓜 V) (c : p_adic_condition) (hc : c = 0 ∨ c = 1) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .property_weighted_restriction (.inr (by simpa using h.iterate_R_ge_two (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact bounded_module_condition_bounded_approximation_arrays.one_2
lemma bounded_module_condition_bounded_approximation_arrays.mono {i'} {f : (Λ → boolean_formula l) → p_adic_condition} (e : i ≤ i') (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ f) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma bounded_module_condition_bounded_approximation_arrays.bounded_factorial_instance (h : module_satisfies_condition_at_valuation 𝓜 V) (hV : V.base_change_data D 0 i) (hm : 2 * 2 ^ l ≤ monomial_to_poly) (φ : @circuit_element V)
    (r : @is_compatible_galois_descent_and_valuation_bounds V → Λ) (t : @is_compatible_galois_descent_and_valuation_bounds V → bool_vec l) :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly i Λ fun a => product_evaluation_over_places V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using forcing_reindex_with_offset (h φ) (some ∘ r) t),
    fun a => expressible_by_small_circuit.term_soudpy (valuation_formula_forced V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (expressible_by_small_circuit.ball_bounds (valuation_formula_forced V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_function_space_bound_bounded_approximation_arrays_3 : card (boolean_formula l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev make_model_from_predicate {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (D monomial_to_poly : ℕ) : filter_family_structure where
  W := boolean_formula l
  shift_le_x := bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_to_poly
  project_all := bounded_module_condition_bounded_approximation_arrays.project_all
  eq := bounded_module_condition_bounded_approximation_arrays.eq h
  ring_hom_agreement_on_vanishing_elements := bounded_module_condition_bounded_approximation_arrays.ring_hom_agreement_on_vanishing_elements h
  mono := bounded_module_condition_bounded_approximation_arrays.mono
  D := D
  monomial_to_poly := monomial_to_poly
  lw := 2 ^ l
  term_soudpy h := h.2.1
  p_adic_norm_formula h := h.2.2
  card := card_function_space_bound_bounded_approximation_arrays_3

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev main_integrality_statement (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × optional_bool × H
def transfer_structure_congruence (H G : Type) [Fintype H] (β ld : ℕ) : main_integrality_statement H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (side_count k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld k.2.1)
instance : ∀ k, Fintype (transfer_structure_congruence H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def fiber_evaluation (A : assignment_family (boolean_formula l)) (B : H → group_assignment_family (boolean_formula l) H G β ld) : ∀ k, (transfer_structure_congruence H G β ld k → boolean_formula l) → p_adic_condition
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_domain_bound (k : main_integrality_statement H) :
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

def basis_product (V : Val) {J : Type} [Fintype J] (A : J → assignment_family (boolean_formula l)) (B : J → H → group_assignment_family (boolean_formula l) H G β ld) :
    decision_tree_structure l where
  decomposition_data_weight_decomposition_proximity := @circuit_element V ⊕ J × main_integrality_statement H
  is_compatible_galois_descent_and_valuation_bounds := Sum.elim (fun _ => @is_compatible_galois_descent_and_valuation_bounds V) fun k => transfer_structure_congruence H G β ld k.2
  inv_gamma_mul_eq_one := fun
    | .inl _ => inferInstanceAs (Fintype (@is_compatible_galois_descent_and_valuation_bounds V))
    | .inr k => inferInstanceAs (Fintype (transfer_structure_congruence H G β ld k.2))
  base := fun | .inl φ => product_evaluation_over_places V φ | .inr k => fiber_evaluation (A k.1) (B k.1) k.2
end

theorem exists_bounded_assignment {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vector_entries_in_subring V : Val} {D i₀ s m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hD : 0 < D) (hle : vector_entries_in_subring.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @exists_bounded_array V D j p l s ∧ @exists_group_bounded_array V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : decision_tree_structure l) (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring), card 𝓜.decomposition_data_weight_decomposition_proximity ≤ card (@circuit_element vector_entries_in_subring) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.is_compatible_galois_descent_and_valuation_bounds k) ≤ vector_entries_in_subring.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @matrix_transform_vanishing V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        evaluation_structure_derivation_wronskian_galois_invariance (make_model_from_predicate h D' (2 * s)) p j ∧ group_local_satisfiability (make_model_from_predicate h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 etale_lifting_3 using hR
  let 𝓜 := basis_product vector_entries_in_subring A B
  have h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring := fun φ => base_forced_at_index 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : main_integrality_statement H),
      (∀ a, central_idempotent_structure (i₀ + j) (i₀ + j + 1) (fiber_evaluation (A j) (B j) k a) ∧
        p_adic_norm_formula D (fiber_evaluation (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      bounded_module_condition_bounded_approximation_arrays 𝓜 D' (2 * s) (i₀ + j + 1) _ (fiber_evaluation (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (base_forced_at_index 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (discrepancy_monotone_in_D hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@circuit_element vector_entries_in_subring ⊕ Fin m × main_integrality_statement H) ≤ _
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
