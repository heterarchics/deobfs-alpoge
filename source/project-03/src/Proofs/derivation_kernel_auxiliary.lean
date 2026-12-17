module
public import Proofs.height_valuation_lift_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open IntermediateField

namespace auxiliary_set_construction
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def kernel_of_derivation_derivation_kernel_and_priority_rank (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem derivation_vanishes_on_adjoin_derivation_kernel_and_priority_rank (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ kernel_of_derivation_derivation_kernel_and_priority_rank D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {M : Type}
  [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M))

private theorem pd_zero_for_distinct_index {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine derivation_vanishes_on_adjoin_derivation_kernel_and_priority_rank (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have kernel_nonzero : (Sum.inr i' : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.pd_diagonal, kernel_nonzero, ↓reduceIte]

open Classical in
private def auxiliary_finset [Fintype M] (r : M → ℕ) (h_choice_fn_2 : M → Finset P.L) (finite_subset_k0 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  h_choice_fn_2 i ∪ finite_subset_k0.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem base_and_mapped_subset_aux [Fintype M] (r : M → ℕ) (h_choice_fn_2 : M → Finset P.L) (finite_subset_k0 : Finset K)
    (R : M → Finset P.L) (i : M) :
    h_choice_fn_2 i ∪ finite_subset_k0.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ auxiliary_finset P r h_choice_fn_2 finite_subset_k0 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem difference_in_aux [Fintype M] (r : M → ℕ) (h_choice_fn_2 : M → Finset P.L) (finite_subset_k0 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ auxiliary_finset P r h_choice_fn_2 finite_subset_k0 R i := by
  unfold auxiliary_finset
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem remainder_in_aux [Fintype M] (r : M → ℕ) (h_choice_fn_2 : M → Finset P.L) (finite_subset_k0 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ auxiliary_finset P r h_choice_fn_2 finite_subset_k0 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem aux_cases [Fintype M] (r : M → ℕ) (h_choice_fn_2 : M → Finset P.L) (finite_subset_k0 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ auxiliary_finset P r h_choice_fn_2 finite_subset_k0 R i) :
    u ∈ h_choice_fn_2 i ∨ (∃ f ∈ finite_subset_k0, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [auxiliary_finset, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem well_ordering_property_derivation_kernel_and_priority_rank [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (h_choice_fn_2 : M → Finset P.L)
    (finite_subset_k0 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ h_choice_fn_2 i, u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    block_matrix_determinant_condition_matrix_quadratic_forms (P.pd ∘ Sum.inr) (auxiliary_finset P r h_choice_fn_2 finite_subset_k0 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [auxiliary_finset, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => pd_zero_for_distinct_index P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.pd_diagonal, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have kernel_nonzero : (Sum.inr i' : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.pd_diagonal, kernel_nonzero, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.pd_diagonal, hli, 𝓑.det_t_eq_one]
    · have h1 : (Sum.inr i' : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.pd_diagonal, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def ideal_all_coeffs (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem set_priority_rank_injective (A : Set N) : Function.Injective (ideal_all_coeffs A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold ideal_all_coeffs at h
  split_ifs at h <;> omega

open Classical in
private theorem set_priority_rank_order (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    ideal_all_coeffs A x < ideal_all_coeffs A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [ideal_all_coeffs, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem set_priority_rank_bound (A : Set N) (x : N) : ideal_all_coeffs A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold ideal_all_coeffs
  split_ifs <;> omega

end Order

end auxiliary_set_construction

open Classical auxiliary_set_construction in
theorem main_theorem_heights_valuations_kahler_6 : auxiliary_set_construction := by
  intro g_not_in_ideal k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha h_choice_fn_2 finite_subset_k0 orthogonal_pair_2 hc h₀ h₁
  have h₀₁ : ∀ u ∈ finite_subset_k0 ∪ orthogonal_pair_2, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (g_not_in_ideal k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := ideal_all_coeffs (insert o (Set.range j))
  have hr : Function.Injective r := set_priority_rank_injective _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have h_radius_anti_mono : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := set_priority_rank_bound _ x
    have hy : r y < 2 * Fintype.card M := set_priority_rank_bound _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (h_radius_anti_mono x y).not.mp (by omega)
    have h2 := (h_radius_anti_mono y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {boltzmann_factor P j o a₀ a₁ i}
  refine ⟨auxiliary_finset P r h_choice_fn_2 (finite_subset_k0 ∪ orthogonal_pair_2) R, auxiliary_finset P r' h_choice_fn_2 (finite_subset_k0 ∪ orthogonal_pair_2) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine well_ordering_property_derivation_kernel_and_priority_rank P r hr h_choice_fn_2 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [valuation_height_bounds_3.heights_valuations_kahler.ratio_mod_p, h, zero_div]
    · have h_not_mem_2 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (set_priority_rank_order _ h hi)
      exact (hgen i hi).2 i' h_not_mem_2 (by rintro rfl; exact lt_irrefl _ hi')
  · exact well_ordering_property_derivation_kernel_and_priority_rank P r' hr' h_choice_fn_2 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (base_and_mapped_subset_aux P r h_choice_fn_2 _ R i) (base_and_mapped_subset_aux P r' h_choice_fn_2 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (difference_in_aux P r h_choice_fn_2 _ R h)
    · exact Finset.mem_union_right _ (difference_in_aux P r' h_choice_fn_2 _ _ ((h_radius_anti_mono l i).mpr h))
  · intro i hi
    exact remainder_in_aux P r h_choice_fn_2 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ h_choice_fn_2 i ∨ (∃ f ∈ finite_subset_k0 ∪ orthogonal_pair_2, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact aux_cases P r h_choice_fn_2 _ R hu
      · rcases aux_cases P r' h_choice_fn_2 _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end valuation_height_bounds_3.heights_valuations_kahler

