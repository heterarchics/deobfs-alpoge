module

public import Proofs.bounded_approximation_arrays
public import Proofs.discriminant_count_monotone

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def product_evaluation_over_places (V : Val) (φ : @circuit_element V) (u : @height_bound_number_field V → boolean_formula l) : nnreal_weighted_index := ∏ p, @circuit_element.ev V φ fun r => u r p

def module_satisfies_condition_at_valuation (𝓜 : decision_tree_structure l) (V : Val) : Prop := ∀ φ : @circuit_element V, 𝓜.solution_point_data (@height_bound_number_field V) (product_evaluation_over_places V φ)

lemma module_condition_preserved_under_reindexing {𝓜 : decision_tree_structure l} {f : (Λ → boolean_formula l) → nnreal_weighted_index} (h : 𝓜.solution_point_data Λ f) (r : Λ → Option Λ') (t : Λ → bool_vec l) :
    𝓜.solution_point_data Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma base_element_satisfies_module_condition (𝓜 : decision_tree_structure l) (k : 𝓜.bool_prod_fin_succ2) : 𝓜.solution_point_data (𝓜.height_bound_number_field k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma product_evaluation_divisibility (V : Val) (φ : @circuit_element V) : @poly_over_mv_poly V _ l (2 ^ l) (product_evaluation_over_places V φ) := by
  refine ⟨Empty, bool_vec l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [product_evaluation_over_places]

lemma module_satisfies_condition_at_valuation.computable_binary_composition_computable_function_closure_5 {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.solution_point_data Λ fun a => ite_one_zero (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := module_condition_preserved_under_reindexing (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [product_evaluation_over_places, circuit_element.ev, ← prod_ite_eq_ite_all, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def bounded_module_condition_bounded_approximation_arrays (𝓜 : decision_tree_structure l) (D monomial_product_def_monomial_vanishing i : ℕ) (Λ : Type) (f : (Λ → boolean_formula l) → nnreal_weighted_index) : Prop :=
  (f = 1 ∨ 𝓜.solution_point_data Λ f) ∧ (∀ a, support_in_range 0 i (f a)) ∧ ∀ a, norm_from_origin D (f a) ≤ 2 ^ monomial_product_def_monomial_vanishing

section
variable {𝓜 : decision_tree_structure l} {D monomial_product_def_monomial_vanishing i : ℕ} {V : Val}
lemma bounded_module_condition_bounded_approximation_arrays.multi_poly_index_map {f : (Λ → boolean_formula l) → nnreal_weighted_index} (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ f) (r : Λ → Option Λ') :
    bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using module_condition_preserved_under_reindexing h r 0
lemma bounded_module_condition_bounded_approximation_arrays.weighted_by_measure {f : (Λ → boolean_formula l) → nnreal_weighted_index} (h : f = 1 ∨ 𝓜.solution_point_data Λ f) (hs : ∀ a, is_sign_type_value (f a)) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ f :=
  ⟨h, fun a => (hs a).case_2, fun a => (hs a).bounded_z_le_R.trans (one_le_pow₀ one_le_two)⟩
lemma bounded_module_condition_bounded_approximation_arrays.one_2 : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ 1 := .weighted_by_measure (.inl rfl) fun _ => .one_2
lemma bounded_module_condition_bounded_approximation_arrays.eq (h : module_satisfies_condition_at_valuation 𝓜 V) (j k : Λ) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ fun a => ite_one_zero (a j = a k) :=
  .weighted_by_measure (.inr (by simpa [funext_iff] using h.computable_binary_composition_computable_function_closure_5 Eq (some j) (some k))) fun _ => .ite_one_zero _
lemma bounded_module_condition_bounded_approximation_arrays.card_le_pow_self (h : module_satisfies_condition_at_valuation 𝓜 V) (c : nnreal_weighted_index) (hc : c = 0 ∨ c = 1) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .weighted_by_measure (.inr (by simpa using h.computable_binary_composition_computable_function_closure_5 (fun _ _ => False) none none)) fun _ => .zero_2
  · exact .one_2
lemma bounded_module_condition_bounded_approximation_arrays.mono {i'} {f : (Λ → boolean_formula l) → nnreal_weighted_index} (e : i ≤ i') (h : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ f) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma bounded_module_condition_bounded_approximation_arrays.bool_case_object (h : module_satisfies_condition_at_valuation 𝓜 V) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D 0 i) (hm : 2 * 2 ^ l ≤ monomial_product_def_monomial_vanishing) (φ : @circuit_element V) (r : @height_bound_number_field V → Λ)
    (t : @height_bound_number_field V → bool_vec l) : bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing i Λ fun a => product_evaluation_over_places V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (module_condition_preserved_under_reindexing (h φ) (fun j => some (r j)) t),
    fun a => expressible_by_small_circuit.case_2 (product_evaluation_divisibility V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (expressible_by_small_circuit.bounded_z_le_R (product_evaluation_divisibility V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_le_tower_bound : card (boolean_formula l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev make_model_from_predicate {𝓜 : decision_tree_structure l} {V : Val} (h : module_satisfies_condition_at_valuation 𝓜 V) (D monomial_product_def_monomial_vanishing : ℕ) : filter_family_structure where
  W := boolean_formula l
  solution_point_data := bounded_module_condition_bounded_approximation_arrays 𝓜 D monomial_product_def_monomial_vanishing
  multi_poly_index_map := bounded_module_condition_bounded_approximation_arrays.multi_poly_index_map
  eq := bounded_module_condition_bounded_approximation_arrays.eq h
  card_le_pow_self := bounded_module_condition_bounded_approximation_arrays.card_le_pow_self h
  mono := bounded_module_condition_bounded_approximation_arrays.mono
  D := D
  monomial_product_def_monomial_vanishing := monomial_product_def_monomial_vanishing
  lw := 2 ^ l
  case_2 h := h.2.1
  norm_from_origin h := h.2.2
  card := card_le_tower_bound

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev index_type_bounded_approximation_arrays (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × optional_bool × H
def transfer_structure_congruence (H G : Type) [Fintype H] (β ld : ℕ) : index_type_bounded_approximation_arrays H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (side_count k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld k.2.1)
instance : ∀ k, Fintype (transfer_structure_congruence H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def fiber_evaluation (A : assignment_family (boolean_formula l)) (B : H → group_assignment_family (boolean_formula l) H G β ld) : ∀ k, (transfer_structure_congruence H G β ld k → boolean_formula l) → nnreal_weighted_index
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma fiber_card_bound_bounded_approximation_arrays (k : index_type_bounded_approximation_arrays H) : card (transfer_structure_congruence H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (side_count x y)) ≤ _
    have : side_count x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld s)) ≤ _
    have : group_side_count (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [group_side_count]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def extended_model (V : Val) {J : Type} [Fintype J] (A : J → assignment_family (boolean_formula l)) (B : J → H → group_assignment_family (boolean_formula l) H G β ld) : decision_tree_structure l where
  bool_prod_fin_succ2 := @circuit_element V ⊕ J × index_type_bounded_approximation_arrays H
  height_bound_number_field := Sum.elim (fun _ => @height_bound_number_field V) fun k => transfer_structure_congruence H G β ld k.2
  choice_alpha_exponential_bound := fun | .inl _ => inferInstanceAs (Fintype (@height_bound_number_field V)) | .inr k => inferInstanceAs (Fintype (transfer_structure_congruence H G β ld k.2))
  base := fun | .inl φ => product_evaluation_over_places V φ | .inr k => fiber_evaluation (A k.1) (B k.1) k.2
end

theorem exists_reduced_psi {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vector_entries_in_subring V : Val} {D i₀ s m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hD : 0 < D) (hle : vector_entries_in_subring.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @exists_bounded_array V D j p l s ∧ @exists_group_bounded_array V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : decision_tree_structure l) (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring), card 𝓜.bool_prod_fin_succ2 ≤ card (@circuit_element vector_entries_in_subring) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.height_bound_number_field k) ≤ vector_entries_in_subring.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @poly_over_mv_poly V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → local_satisfiability (make_model_from_predicate h D' (2 * s)) p j ∧ group_local_satisfiability (make_model_from_predicate h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B exponential_size_bound product_le_exponential using fun j => (hg' j).2
  refine ⟨extended_model vector_entries_in_subring A B, fun φ => base_element_satisfies_module_condition (extended_model vector_entries_in_subring A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [optional_bool, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vector_entries_in_subring.a) ≤ _
      simp; omega
    · exact (fiber_card_bound_bounded_approximation_arrays k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@degree_monotone_circuit_complexity_encoding V _ _ _ _ (expressible_by_small_circuit.lift' hle (product_evaluation_divisibility vector_entries_in_subring φ)) hs, (a2 j ..).1, (product_le_exponential j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : index_type_bounded_approximation_arrays H, (∀ a, support_in_range (i₀ + j) (i₀ + j + 1) (fiber_evaluation (A j) (B j) k a) ∧
        norm_from_origin D (fiber_evaluation (A j) (B j) k a) ≤ 2 ^ (2 * s)) → bounded_module_condition_bounded_approximation_arrays (extended_model vector_entries_in_subring A B) D' (2 * s) (i₀ + j + 1) _ (fiber_evaluation (A j) (B j) k) :=
      fun k h => ⟨.inr (base_element_satisfies_module_condition (extended_model vector_entries_in_subring A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (count_monotone_decreasing_in_discriminant hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).prop_antitone_in_c hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (exponential_size_bound j q x).prop_antitone_in_c hD hD', fun st v => key (.inr (q, st, v)) (product_le_exponential j q st v).2⟩⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
