module

public import Proofs.annihilator_idempotent
public import Proofs.measure_cell_lattice

@[expose] public section

open MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance

variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : measure_cell_structure Ω (M.Sub Unit))

theorem measurable_idempotent_existence : ∃ e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.sub_map_by_endomorphism (e E) ⊤ = C.cell E ∧ Sub.sub_map_by_endomorphism (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (compl_pair_gives_idempotent (C.cell_complement_is_compl hE)).choose else 0,
    fun E hE => by simpa [hE] using (compl_pair_gives_idempotent (C.cell_complement_is_compl hE)).choose_spec⟩

theorem equality_on_cells_implies_equal {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.sub_comap_by_endomorphism (f - g) ⊥ := fun G hG h₁ h₂ => Sub.le_iff_forall_b_le.2 fun x hx => by
    simpa [Sub.mem_comap_algEndo, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.sub_comap_by_endomorphism (f - g) ⊥ := by
    intro A hA h_le_sup_left
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => h_le_sup_left.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.cell_additive _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.sub_comap_by_endomorphism (f - g) ⊥ := by
    rw [← (C.cell_complement_is_compl hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (annihilator_top_eq_bot_iff.1 (le_bot_iff.1 ((Sub.gc_map_comap_algEndo _).le_iff_le.2 htop)))

section proof_section
variable {C} {e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.sub_map_by_endomorphism (e E) ⊤ = C.cell E ∧ Sub.sub_map_by_endomorphism (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem idempotent_on_subset_is_identity (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact idempotent_annihilator_fixes (he E hE).1
    ((he E hE).2.1 ▸ Sub.le_iff_forall_b_le.1 (C.cell_monotone_ae_subset hG hE h.eventuallyLE) hx) ()

theorem idempotent_on_complement_is_zero (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact orthogonal_annihilator_vanishes (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.le_iff_forall_b_le.1 (C.cell_monotone_ae_subset hG hE.compl h.eventuallyLE) hx) ()

theorem measure_univ_eq_one : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine idempotent_unique_by_complement_pair h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.cell_univ_eq_top, Sub.sub_map_by_endomorphism_one]
  · rw [h₂, Set.compl_univ, C.cell_empty_is_bot, sub_self, Sub.sub_map_by_endomorphism_zero]

theorem measure_inter_mul (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine equality_on_cells_implies_equal C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [idempotent_on_subset_is_identity he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [idempotent_on_subset_is_identity he hEF hG hx (Set.subset_inter h₁ h₂), idempotent_on_subset_is_identity he hE hG hx h₁]
    · rw [idempotent_on_complement_is_zero he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        idempotent_on_complement_is_zero he hE hG hx h₁]
  · rw [idempotent_on_complement_is_zero he hF hG hx h₂, map_zero,
      idempotent_on_complement_is_zero he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem measure_union_add (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine equality_on_cells_implies_equal C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [idempotent_on_subset_is_identity he hEF hG hx (h₁.trans Set.subset_union_left), idempotent_on_subset_is_identity he hE hG hx h₁,
      idempotent_on_complement_is_zero he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [idempotent_on_complement_is_zero he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [idempotent_on_subset_is_identity he hEF hG hx (h₂.trans Set.subset_union_right), idempotent_on_subset_is_identity he hF hG hx h₂]
    · rw [idempotent_on_complement_is_zero he hF hG hx h₂, idempotent_on_complement_is_zero he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem cond_cw_characterization (S : M.Sub Unit) :
    C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Sub.sub_map_by_endomorphism (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [idempotent_decomposition_of_submodule (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end proof_section

end entropy_decomposition_determinant.submodule_rank_support
