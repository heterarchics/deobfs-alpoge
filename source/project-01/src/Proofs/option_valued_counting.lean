module

public import Proofs.power_two_div_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.surjective_valuation_structure
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

variable {O P Q G J J' : Type}

abbrev sigma_fst_is_type_fn [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) φ v (some p)

def injective_on_some (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma select_as_sum (φ : O → Option P) (v : O → F) (p : P) : sigma_fst_is_type_fn φ v p = ∑ o, is_unit_of_is_unit_submodule (φ o = some p) * v o := by
  simp [sigma_fst_is_type_fn, indicator_weighted_sum_circuit_complexity_encoding]

lemma select_unique_preimage (h : injective_on_some φ) {o : O} (e : φ o = some p) : sigma_fst_is_type_fn φ v p = v o := by
  rw [select_as_sum, Fintype.sum_eq_single o fun o' n => by rw [indicator_of_false fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma count_zero_when_no_match (e : ∀ o, φ o ≠ some p) : sigma_fst_is_type_fn φ v p = 0 := by
  rw [select_as_sum]; exact sum_eq_zero fun o _ => by rw [indicator_of_false (e o), zero_mul]

lemma count_one_implies_exists (e : sigma_fst_is_type_fn φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [count_zero_when_no_match fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma count_congruence {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : sigma_fst_is_type_fn φ v p = sigma_fst_is_type_fn φ' v q := by
  simp only [select_as_sum, e]

lemma count_bind_composition [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    sigma_fst_is_type_fn ψ (sigma_fst_is_type_fn φ v) q = sigma_fst_is_type_fn (fun o => (φ o).bind ψ) v q := by
  simp only [select_as_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [prop_to_field_indicator_unfold]
end

def zmod_matrix_is_integer_lift (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma extract_left_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : zmod_matrix_is_integer_lift Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold zmod_matrix_is_integer_lift
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma injective_on_some.zmod_matrix_is_integer_lift {Ψ : O → Option (G × (J ⊕ P))} (h : injective_on_some Ψ) : injective_on_some (zmod_matrix_is_integer_lift Ψ) := fun a b p e e' =>
  h a b _ (extract_left_iff.1 e) (extract_left_iff.1 e')

def swap_sum_components (Ψ : O → Option (G × (J ⊕ P))) (ker_cod_restrict : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (ker_cod_restrict (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {ker_cod_restrict : G × J → Option (G × Q)} {o : O} {g : G}

lemma swap_sum_inl_iff {q : Q} : swap_sum_components Ψ ker_cod_restrict o = some (g, .inl q) ↔ (zmod_matrix_is_integer_lift Ψ o).bind ker_cod_restrict = some (g, q) := by
  unfold swap_sum_components zmod_matrix_is_integer_lift
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma swap_sum_inr_iff {j : P} : swap_sum_components Ψ ker_cod_restrict o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold swap_sum_components
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma injective_on_some.swap_sum_components (h : injective_on_some Ψ) (h' : injective_on_some ker_cod_restrict) : injective_on_some (swap_sum_components Ψ ker_cod_restrict) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (swap_sum_inl_iff.1 e)
    obtain ⟨p', phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := Option.bind_eq_some_iff.1 (swap_sum_inl_iff.1 e')
    obtain rfl := h' _ _ _ e2 bounded_rational_projection_from_linear_map
    exact h.zmod_matrix_is_integer_lift _ _ _ e1 phi_preserves_sum_condition
  · exact h _ _ _ (swap_sum_inr_iff.1 e) (swap_sum_inr_iff.1 e')

lemma swap_sum_nonempty (h : Ψ o ≠ none) (h' : ∀ p, zmod_matrix_is_integer_lift Ψ o = some p → ker_cod_restrict p ≠ none) : swap_sum_components Ψ ker_cod_restrict o ≠ none := by
  unfold swap_sum_components
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (extract_left_iff.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma swap_sum_count_inl (q : Q) : sigma_fst_is_type_fn (swap_sum_components Ψ ker_cod_restrict) v (g, .inl q) = sigma_fst_is_type_fn ker_cod_restrict (sigma_fst_is_type_fn (zmod_matrix_is_integer_lift Ψ) v) (g, q) := by
  rw [count_bind_composition]; exact count_congruence fun _ => swap_sum_inl_iff
lemma swap_sum_count_inr (j : P) : sigma_fst_is_type_fn (swap_sum_components Ψ ker_cod_restrict) v (g, .inr j) = sigma_fst_is_type_fn Ψ v (g, .inr j) := count_congruence fun _ => swap_sum_inr_iff
lemma extract_left_count_eq (p : G × J) : sigma_fst_is_type_fn (zmod_matrix_is_integer_lift Ψ) v p = sigma_fst_is_type_fn Ψ v (p.1, .inl p.2) := count_congruence fun _ => extract_left_iff
end

def advance_and_pair {T : ℕ} (d : P → bool_vec T) (φ : bool_vec T → J → Option P) (o : bool_vec T × J) : Option (bool_vec T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → bool_vec T} {φ : bool_vec T → J → Option P}
lemma step_fun_eq_some_iff {o : bool_vec T × J} {p : bool_vec T × P} : advance_and_pair d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold advance_and_pair
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma injective_on_some.advance_and_pair (h : ∀ g, injective_on_some (φ g)) : injective_on_some (advance_and_pair d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := step_fun_eq_some_iff.1 e
  obtain ⟨phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := step_fun_eq_some_iff.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans bounded_rational_projection_from_linear_map.symm)
  exact congrArg _ (h g a b _ e1 phi_preserves_sum_condition)

lemma step_fun_sum_commutes [Fintype J] (v : bool_vec T × J → F) (g : bool_vec T) (p : P) :
    sigma_fst_is_type_fn (advance_and_pair d φ) v (g + d p, p) = sigma_fst_is_type_fn (φ g) (fun a => v (g, a)) p := by
  simp only [select_as_sum, step_fun_eq_some_iff, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.surjective_valuation_structure
