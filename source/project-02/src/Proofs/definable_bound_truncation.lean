import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
open bounded_height_framework.algebraic_independence_bounding MvPolynomial computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem definable_monotone_in_bound {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (le : b ≤ b') : bounded_complexity_transcendence_main_implications b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem definable_respects_logical_equivalence {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (e : ∀ y, S y ↔ R y) : bounded_complexity_transcendence_main_implications b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem definable_conjunction_bound (L : computable_complexity_class G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (h' : bounded_complexity_transcendence_main_implications b S) :
    bounded_complexity_transcendence_main_implications (G (b + 2)) fun y => R y ∧ S y := by
  refine definable_respects_logical_equivalence (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact definable_monotone_in_bound h' (Nat.le_add_right _ _)
    · exact definable_monotone_in_bound h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem definable_equality_of_variables (L : computable_complexity_class G) (u w : V) :
    bounded_complexity_transcendence_main_implications (G (mv_poly_size (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  definable_respects_logical_equivalence ((L.zero Bool (X true - X false) _ le_rfl).reindex_chain fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def step_indicator_diff_orthogonal_pair_lattice_steps {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def definable_at_index {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem truncate_preserves_evaluation {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (step_indicator_diff_orthogonal_pair_lattice_steps n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  rw [dif_pos hi]
  cases frame_derivative_formula : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j frame_derivative_formula

theorem definable_at_index_bound (L : computable_complexity_class G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, bounded_complexity_transcendence_main_implications b (T j)) (hb : G 0 ≤ b) (i : Fin n) : bounded_complexity_transcendence_main_implications b (definable_at_index v T i) := by
  show bounded_complexity_transcendence_main_implications b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact definable_monotone_in_bound (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact definable_monotone_in_bound (L.pure _ True 0) hb
    | inr j => exact (hT j).reindex_chain (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem definable_at_index_iff {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (frame_derivative_formula : v i = some (.inr j)) :
    definable_at_index v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold definable_at_index
  rw [frame_derivative_formula]
  exact Iff.of_eq (congrArg (T j) e)

theorem definable_at_index_of_all {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    definable_at_index v T i (Sum.elim y u) := by
  cases frame_derivative_formula : v i with
  | none => simp [definable_at_index, frame_derivative_formula]
  | some s =>
    cases s with
    | inl k => simp [definable_at_index, frame_derivative_formula]
    | inr j => exact (definable_at_index_iff frame_derivative_formula).2 (h j frame_derivative_formula)

end bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
