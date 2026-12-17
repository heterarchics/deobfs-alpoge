import Mathlib
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B.ring_hom_row_transfer
open Set AlgebraicIndependent
variable {A L L' : Type} [Field A] [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev vanishing_ideal_cone_geometry (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y
theorem member_is_algebraic (h : y ∈ S) : vanishing_ideal_cone_geometry S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure (f : L →+* L') (h : vanishing_ideal_cone_geometry S y) : vanishing_ideal_cone_geometry (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem algebraic_over_range_iff [Algebra A L] : vanishing_ideal_cone_geometry (range (algebraMap A L)) y ↔ IsAlgebraic A y := by
  rw [vanishing_ideal_cone_geometry, ← RingHom.coe_range, Subring.closure_eq]
  exact isAlgebraic_ringHom_iff_of_comp_eq (RingEquiv.ofBijective (algebraMap A L).rangeRestrict
    ⟨(algebraMap A L).rangeRestrict.injective, RingHom.rangeRestrict_surjective _⟩) (RingHom.id L) Function.injective_id rfl
theorem algebraic_over_adjoin_basis_union [Algebra A L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis A t) (y : L) : vanishing_ideal_cone_geometry (range (algebraMap A L) ∪ range t) y := by
  rw [vanishing_ideal_cone_geometry, ← Algebra.adjoin_eq_ring_closure]
  exact h.isAlgebraic.isAlgebraic y
theorem top {Ω ι : Type} [Field Ω] [Algebra A L] [Algebra Ω L'] {φ : A →+* Ω} {j : L →+* L'} (h : ∀ c, j (algebraMap A L c) = algebraMap Ω L' (φ c))
    (t : IntermediateField.adjoin Ω (range j) = ⊤) {g : ι → L} (hg : IntermediateField.adjoin A (range g) = ⊤) : IntermediateField.adjoin Ω (range (j ∘ g)) = ⊤ :=
  top_unique (t.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun r => (IntermediateField.adjoin_le_iff
    (T := ((IntermediateField.adjoin Ω (range (j ∘ g))).toSubfield.comap j).toIntermediateField fun c =>
      Subfield.mem_comap.2 (by rw [h]; exact IntermediateField.algebraMap_mem _ _))).2
    (range_subset_iff.2 fun l => IntermediateField.subset_adjoin Ω (range (j ∘ g)) ⟨l, rfl⟩) (hg.ge (IntermediateField.mem_top (x := r))))))

variable [CharZero L]
theorem dependent_iff_matroid_closure : vanishing_ideal_cone_geometry S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem vanishing_ideal_cone_geometry.trans (h : vanishing_ideal_cone_geometry S y) (h' : ∀ s ∈ S, vanishing_ideal_cone_geometry S' s) : vanishing_ideal_cone_geometry S' y :=
  dependent_iff_matroid_closure.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => dependent_iff_matroid_closure.1 (h' s m)) (dependent_iff_matroid_closure.1 h))
theorem algebraic_over_trans_basis [Algebra (AlgebraicClosure ℚ) L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis (AlgebraicClosure ℚ) t) (y : L) : vanishing_ideal_cone_geometry (range t) y :=
  (algebraic_over_adjoin_basis_union h y).trans (by
    rintro _ (⟨c, rfl⟩ | m)
    · exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c)).ringHom_of_comp_eq (Int.castRingHom _)
        (algebraMap (AlgebraicClosure ℚ) L) Int.cast_injective (RingHom.ext_int _ _)
    · exact member_is_algebraic m)
end ideal_saturation_main_theorems.B.ring_hom_row_transfer
