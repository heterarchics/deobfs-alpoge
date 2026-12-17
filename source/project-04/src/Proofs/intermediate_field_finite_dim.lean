module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem intermediate_field_from_subgroup_index {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : E.fixingSubgroup ≤ S) :
    ∃ F' : IntermediateField F (AlgebraicClosure F), FiniteDimensional F F' ∧
      finrank F F' ≤ S.index ∧ F'.fixingSubgroup ≤ S := by
  have w_is_open : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hS E.fixingSubgroup_isOpen
  have fixing_subgroup_eq : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen w_is_open⟩
  have hfin : finrank F (IntermediateField.fixedField S) = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing_subgroup_eq]
  have h_index_ne_zero : E.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have index_ne_zero_2 : S.index ≠ 0 := fun h0 =>
    h_index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hS))
  have : FiniteDimensional F (IntermediateField.fixedField S) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.pos_of_ne_zero index_ne_zero_2)
  exact ⟨IntermediateField.fixedField S, this, hfin.le, fixing_subgroup_eq.le⟩

end valuation_height_bounds_4.entropy_structure
