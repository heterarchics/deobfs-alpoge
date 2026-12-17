import Proofs.lattice_basis_filtration

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open Module Matrix

namespace injective_matrix_row_span

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem injective_mulVec_implies_rows_span_full (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end injective_matrix_row_span

open injective_matrix_row_span in
theorem rows_span_full_corollary : injective_matrix_row_span := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' L M.row
  rw [injective_mulVec_implies_rows_span_full M h] at h_deformation
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_deformation.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end bounded_height_framework_2.witt_vector_valuation_filtration
