import Mathlib
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.monomial_ideal_ordering

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

private theorem sort_image_eq_map_sort {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ?_
  intro b
  simp [Finset.mem_sort]

theorem finset_image_sort_formula {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    positions_list (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [sorted_finset_to_nat_list_eq, sort_image_eq_map_sort φ hφ J, List.map_map]
  rfl

theorem lex_map_strict_mono_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (l l' : List α) :
    List.Lex (· < ·) (l.map f) (l'.map f) ↔ List.Lex (· < ·) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_true List.Lex.nil List.Lex.nil
  | cons a s ih =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_cons, List.cons_lex_cons_iff]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl (hf.lt_iff_lt.mp h)
        · exact Or.inr ⟨hf.injective h, (ih t).mp h2⟩
      · rintro (h | ⟨rfl, h2⟩)
        · exact Or.inl (hf h)
        · exact Or.inr ⟨rfl, (ih t).mpr h2⟩

theorem lex_image_iff_lex {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (positions_list (J.image φ)) (positions_list (J'.image φ)) ↔
      List.Lex (· < ·) (positions_list J) (positions_list J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := lex_map_strict_mono_iff _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := lex_map_strict_mono_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [finset_image_sort_formula φ hφ J, finset_image_sort_formula φ hφ J',
    sorted_finset_to_nat_list_eq, sorted_finset_to_nat_list_eq]
  exact h1.trans h2.symm

theorem strict_mono_preserves_lex_order_proof : strict_mono_preserves_lex_order :=
  fun _ _ f hf J J' _ => (lex_image_iff_lex f hf J J').symm

theorem finset_min_characterization {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, map_4, hat, exists_orthogonal_nilpotent_element⟩
    have h_a_le_d : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨map_4, hat⟩)
    have kernel_nonzero : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, h_a_le_d⟩
    have h_not_mem_2 : ((s \ t) ∪ (t \ s)).min' kernel_nonzero ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ kernel_nonzero
    have v_le_bound_expr : ((s \ t) ∪ (t \ s)).min' kernel_nonzero ∈ s ∧ ((s \ t) ∪ (t \ s)).min' kernel_nonzero ∉ t := by
      rcases Finset.mem_union.mp h_not_mem_2 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a h_a_le_d)
          (not_le.mpr (exists_orthogonal_nilpotent_element _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' kernel_nonzero, v_le_bound_expr.1, v_le_bound_expr.2, ?_⟩
    intro b hb
    have h_derivative_2 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact h_derivative_2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact h_derivative_2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, map_4, hat, exists_orthogonal_nilpotent_element⟩
    refine ⟨a, map_4, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((exists_orthogonal_nilpotent_element b h).mpr hbt) hbs

def reverse_index_ideal_sheaf_list_equivalence (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem reverse_index_lt_iff {n : ℕ} (j j' : Fin n) :
    reverse_index_ideal_sheaf_list_equivalence n j < reverse_index_ideal_sheaf_list_equivalence n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [reverse_index_ideal_sheaf_list_equivalence, Fin.lt_def]
  omega

theorem reverse_index_injective {n : ℕ} : Function.Injective (reverse_index_ideal_sheaf_list_equivalence n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem finset_binary_weight_equals_sum_powers {n : ℕ} (J : Finset (Fin n)) :
    _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J = ∑ e ∈ J.image (reverse_index_ideal_sheaf_list_equivalence n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, reverse_index_ideal_sheaf_list_equivalence n a = reverse_index_ideal_sheaf_list_equivalence n b → a = b :=
    fun a _ b _ h => reverse_index_injective h
  rw [Finset.sum_image hinj]
  rfl

theorem finset_order_characterization {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J' < _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [finset_binary_weight_equals_sum_powers]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, coroot_commutes_with_other_e, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro h_intro_102
      exact coroot_commutes_with_other_e (Finset.mem_image_of_mem _ h_intro_102)
    · intro b hb h_left_kernel_8
      have hb1 : reverse_index_ideal_sheaf_list_equivalence n b ∈ J'.image (reverse_index_ideal_sheaf_list_equivalence n) := Finset.mem_image_of_mem _ hb
      have hb2 : reverse_index_ideal_sheaf_list_equivalence n b ∉ J.image (reverse_index_ideal_sheaf_list_equivalence n) := by
        intro hmem
        obtain ⟨c, hc, nu_sum_eq_m⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := reverse_index_injective nu_sum_eq_m
        rw [hcb] at hc
        exact h_left_kernel_8 hc
      exact (reverse_index_lt_iff b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, h_intro_102, exists_orthogonal_nilpotent_element⟩
    refine ⟨reverse_index_ideal_sheaf_list_equivalence n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, nu_sum_eq_m⟩ := Finset.mem_image.mp hmem
      have hca : c = a := reverse_index_injective nu_sum_eq_m
      rw [hca] at hc
      exact h_intro_102 hc
    · rintro f hf h_mem_14
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have h_left_kernel_8 : b ∉ J := by
        intro h_left_kernel_8
        exact h_mem_14 (Finset.mem_image_of_mem _ h_left_kernel_8)
      exact (reverse_index_lt_iff b a).mpr (exists_orthogonal_nilpotent_element b hb h_left_kernel_8)

private theorem list_lex_iff_witness {α : Type*} [LinearOrder α] :
    ∀ (L L' : List α), L.length = L'.length → List.Pairwise (· < ·) L →
      List.Pairwise (· < ·) L' →
      (List.Lex (· < ·) L L' ↔ ∃ a ∈ L, a ∉ L' ∧ ∀ b ∈ L', b ∉ L → a < b) := by
  intro L
  induction L with
  | nil =>
    intro L' hlen _ _
    cases L' with
    | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, -⟩
        simp at ha
    | cons b t => simp at hlen
  | cons a s ih =>
    intro L' hlen hs hL'
    cases L' with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hs hL'
      have hlen' : s.length = t.length := by simpa using hlen
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy a b with hab | hab | hab
      · constructor
        · intro _
          refine ⟨a, by simp, ?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl b)
            · exact absurd (hL'.1 a h) (not_lt.mpr hab.le)
          · intro y hy _
            rcases List.mem_cons.mp hy with h | h
            · rw [h]
              exact hab
            · exact lt_trans hab (hL'.1 y h)
        · intro _
          exact Or.inl hab
      · subst hab
        have ih_applied_2 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, exists_orthogonal_nilpotent_element⟩ := ih_applied_2.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy h_y_pow_ne_zero
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ h_y_pow_ne_zero
                rw [heq]
                simp
              · exact exists_orthogonal_nilpotent_element y hy (fun unique_derivation_implies_homogeneous_irreducibility => h_y_pow_ne_zero (List.mem_cons.mpr (Or.inr unique_derivation_implies_homogeneous_irreducibility)))
        · rintro ⟨x, hx, hxn, exists_orthogonal_nilpotent_element⟩
          refine Or.inr ⟨rfl, ih_applied_2.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy unique_derivation_implies_homogeneous_irreducibility
            refine exists_orthogonal_nilpotent_element y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact unique_derivation_implies_homogeneous_irreducibility h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, exists_orthogonal_nilpotent_element⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := exists_orthogonal_nilpotent_element b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem finset_order_iff_lex {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J' < _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J ↔
      List.Lex (· < ·) (positions_list J) (positions_list J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have witness_not_subset : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have sorted_pairwise_lt : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := lex_map_strict_mono_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := list_lex_iff_witness (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen witness_not_subset sorted_pairwise_lt
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [sorted_finset_to_nat_list_eq, sorted_finset_to_nat_list_eq]
  exact (finset_order_characterization J J').trans (hfin.symm.trans (hA.symm.trans map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm))

theorem finset_encoding_injective {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.ideal_sheaf_smooth_resolution.finset_binary_weight J) := by
  intro J J' h
  have left_kernel_of_one_minus_eps := finset_binary_weight_equals_sum_powers J
  have hJ' := finset_binary_weight_equals_sum_powers J'
  have h1 : (∑ e ∈ J.image (reverse_index_ideal_sheaf_list_equivalence n), 2 ^ e) = (∑ e ∈ J'.image (reverse_index_ideal_sheaf_list_equivalence n), 2 ^ e) := by
    rw [← left_kernel_of_one_minus_eps, ← hJ']
    exact h
  exact Finset.image_injective reverse_index_injective (Finset.geomSum_injective (le_refl 2) h1)

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution
