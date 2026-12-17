import Mathlib
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {α : Type*}

def replace_element_at_index (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem eraseIdx_eq_cons_eraseIdx (E : List α) (j : ℕ) (hj : j < E.length) :
    replace_element_at_index E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [replace_element_at_index, List.getElem?_eq_getElem hj]

theorem eraseIdx_length (E : List α) (j : ℕ) (hj : j < E.length) :
    (replace_element_at_index E j).length = E.length := by
  rw [eraseIdx_eq_cons_eraseIdx E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def index_shift_forward (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem index_shift_forward_zero (j : ℕ) : index_shift_forward j 0 = j := rfl

theorem index_shift_forward_succ (j i : ℕ) : index_shift_forward j (i + 1) = if i < j then i else i + 1 := rfl

theorem index_shift_forward_injective (j : ℕ) : Function.Injective (index_shift_forward j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [index_shift_forward] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [index_shift_forward] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [index_shift_forward] at hab
      split_ifs at hab <;> omega

theorem index_shift_forward_bounded (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : index_shift_forward j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem eraseIdx_getElem_indexed (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (replace_element_at_index E j).length) :
    (replace_element_at_index E j)[i]'hi =
      E[index_shift_forward j i]'(index_shift_forward_bounded E j hj i (by
        rw [eraseIdx_length E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [eraseIdx_length E j hj] at hi; exact hi
  have hlt : index_shift_forward j i < E.length := index_shift_forward_bounded E j hj i hi'
  have key : (replace_element_at_index E j)[i]? = E[index_shift_forward j i]? := by
    rw [eraseIdx_eq_cons_eraseIdx E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, index_shift_forward_zero, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, index_shift_forward_succ]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def index_shift_backward (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem index_shift_backward_at_j (j : ℕ) : index_shift_backward j j = 0 := by
  simp [index_shift_backward]

theorem index_shift_backward_injective (j : ℕ) : Function.Injective (index_shift_backward j) := by
  intro a b hab
  simp only [index_shift_backward] at hab
  split_ifs at hab <;> omega

theorem index_shift_backward_bounded (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    index_shift_backward j i < (replace_element_at_index E j).length := by
  rw [eraseIdx_length E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem getElem_eraseIdx_indexed (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (replace_element_at_index E j)[index_shift_backward j i]'(index_shift_backward_bounded E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : index_shift_backward j i = i + 1 := by
      simp only [index_shift_backward]
      split_ifs <;> omega
    simp [eraseIdx_eq_cons_eraseIdx E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [eraseIdx_eq_cons_eraseIdx E _ hj, index_shift_backward_at_j, List.getElem_cons_zero]
  · have hb : index_shift_backward j i = i := by
      simp only [index_shift_backward]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [eraseIdx_eq_cons_eraseIdx E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_eraseIdx_imp_mem (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ replace_element_at_index E j) : D ∈ E := by
  rw [eraseIdx_eq_cons_eraseIdx E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem mem_or_getElem_eraseIdx {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem mem_imp_mem_eraseIdx (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ replace_element_at_index E j := by
  rw [eraseIdx_eq_cons_eraseIdx E j hj]
  rcases mem_or_getElem_eraseIdx E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have q_exists : (E[j]'hj) = D := Option.some.inj h
    rw [q_exists]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem index_relabel_preserves_ideal_partition {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (q_exists : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → ideal_sheaf_data_restrict (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        ideal_sheaf_data_restrict (E'[i]'h) U = c.pullback_ideal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t is_match_at j_plus_one_le_t
    simp only [Function.comp_apply] at is_match_at j_plus_one_le_t
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t is_match_at j_plus_one_le_t)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [q_exists i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [q_exists i h]
    exact hsome (σ i) (hlt i h) t ht

theorem drop_preserves_validity {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : tale_covering_condition p E) :
    tale_covering_condition p (replace_element_at_index E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_eraseIdx_imp_mem E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (replace_element_at_index E j).length = E.length := eraseIdx_length E j hj
    have hlt : ∀ i, i < (replace_element_at_index E j).length → index_shift_forward j i < E.length := by
      intro i hi
      refine index_shift_forward_bounded E j hj i ?_
      rw [hlen] at hi
      exact hi
    have q_exists : ∀ i, ∀ h : i < (replace_element_at_index E j).length,
        ((replace_element_at_index E j)[i]'h) = E[index_shift_forward j i]'(hlt i h) :=
      fun i h => eraseIdx_getElem_indexed E j hj i h
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := index_relabel_preserves_ideal_partition c a E (replace_element_at_index E j) (index_shift_forward j)
      (index_shift_forward_injective j) hlt q_exists h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ index_shift_forward j, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩

theorem insert_preserves_validity {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : tale_covering_condition p (replace_element_at_index E j)) :
    tale_covering_condition p E := by
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, existence_special_eigenvector⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact aeval_homogeneous_scaling_span_integrality_transcendence D (mem_imp_mem_eraseIdx E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := existence_special_eigenvector x
    refine ⟨U, hxU, m, c, a ∘ index_shift_backward j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti h_inv_bound_2
      have hb := h1 (index_shift_backward j i) (index_shift_backward_bounded E j hj i hi) (index_shift_backward j i')
        (index_shift_backward_bounded E j hj i' hi') t hti h_inv_bound_2
      exact index_shift_backward_injective j hb
    · intro i hi hnone
      rw [getElem_eraseIdx_indexed E j hj i hi]
      exact h2 (index_shift_backward j i) (index_shift_backward_bounded E j hj i hi) hnone
    · intro i hi t hsome
      rw [getElem_eraseIdx_indexed E j hj i hi]
      exact h3 (index_shift_backward j i) (index_shift_backward_bounded E j hj i hi) t hsome

theorem drop_preserves_relation_to_element {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) :
    locally_generated_by_chart p Z (replace_element_at_index E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := morphism_evaluation_at_points x hx
  have hlt : ∀ i, i < (replace_element_at_index E j).length → index_shift_forward j i < E.length := by
    intro i hi
    rw [eraseIdx_length E j hj] at hi
    exact index_shift_forward_bounded E j hj i hi
  have q_exists : ∀ i, ∀ h : i < (replace_element_at_index E j).length,
      ((replace_element_at_index E j)[i]'h) = E[index_shift_forward j i]'(hlt i h) := by
    intro i h
    exact eraseIdx_getElem_indexed E j hj i h
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ :=
    index_relabel_preserves_ideal_partition c a E (replace_element_at_index E j) (index_shift_forward j) (index_shift_forward_injective j)
      hlt q_exists h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ index_shift_forward j, S, q_bracket_bound, pm_identity, ev_negation_identity, hZU⟩

theorem insert_preserves_relation_to_element {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z (replace_element_at_index E j)) :
    locally_generated_by_chart p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := morphism_evaluation_at_points x hx
  have hlt : ∀ i, i < E.length → index_shift_backward j i < (replace_element_at_index E j).length :=
    fun i hi => index_shift_backward_bounded E j hj i hi
  have q_exists : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (replace_element_at_index E j)[index_shift_backward j i]'(hlt i h) :=
    fun i h => getElem_eraseIdx_indexed E j hj i h
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := index_relabel_preserves_ideal_partition c a (replace_element_at_index E j) E (index_shift_backward j)
    (index_shift_backward_injective j) hlt q_exists h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ index_shift_backward j, S, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, h4⟩

end ideal_sheaf_smooth_resolution
