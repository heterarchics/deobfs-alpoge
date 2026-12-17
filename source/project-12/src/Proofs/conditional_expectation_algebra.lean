module

public import Proofs.idempotent_support_lattice
public import Proofs.measure_cell_lattice

@[expose] public section

open MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance

variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : measure_cell_structure Ω (M.Sub Unit))

theorem conditional_expectation_idempotent_decomposition : ∃ e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.map_algEndo (e E) ⊤ = C.cell E ∧ Sub.map_algEndo (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => compl_submodules_from_idempotent (C.cell_complement_isCompl hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem cell_determination_of_element {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ comap_algEndo (f - g) ⊥ :=
    fun G hG s t x hx => mem_comap_algEndo.2 (mem_submodule_bot_iff.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have sup_icIci_family : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ comap_algEndo (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.cell_additive _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← sub_map_top_iff_eq_zero, ← le_bot_iff, gc_map_comap_algEndo, ← (C.cell_complement_isCompl hE).sup_eq_top]
  exact sup_le (sup_icIci_family E hE (.inl subset_rfl)) (sup_icIci_family _ hE.compl (.inr subset_rfl))

section proof_section
variable {C} {e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.map_algEndo (e E) ⊤ = C.cell E ∧ Sub.map_algEndo (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem conditional_expectation_on_subset (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  idempotent_fixes_support (he E hE).1 ((he E hE).2.1.ge (C.cell_monotone_ae hG hE h.eventuallyLE hx)) ()

theorem conditional_expectation_on_complement (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  orthogonal_annihilates_support (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_monotone_ae hG hE.compl h.eventuallyLE hx)) ()

theorem conditional_expectation_univ : e Set.univ = 1 :=
  cell_determination_of_element C .univ .univ fun G hG _ _ _ hx => conditional_expectation_on_subset he .univ hG hx G.subset_univ

theorem conditional_expectation_multiplicative (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine cell_determination_of_element C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [conditional_expectation_on_subset he hF hG hx t]
    obtain s | s := s
    · rw [conditional_expectation_on_subset he hE hG hx s, conditional_expectation_on_subset he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [conditional_expectation_on_complement he hE hG hx s,
        conditional_expectation_on_complement he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [conditional_expectation_on_complement he hF hG hx t, map_zero,
      conditional_expectation_on_complement he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem conditional_expectation_additive (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine cell_determination_of_element C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [conditional_expectation_on_subset he hE hG hx s, conditional_expectation_on_complement he hF hG hx (s.trans h.subset_compl_right), add_zero,
      conditional_expectation_on_subset he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [conditional_expectation_on_complement he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [conditional_expectation_on_subset he hF hG hx t, conditional_expectation_on_subset he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [conditional_expectation_on_complement he hF hG hx t, conditional_expectation_on_complement he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem conditional_expectation_range_characterization (S : M.Sub Unit) : C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Sub.map_algEndo (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [submodule_decompose_by_idempotent (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end proof_section

end entropy_decomposition_determinant.submodule_rank_support
