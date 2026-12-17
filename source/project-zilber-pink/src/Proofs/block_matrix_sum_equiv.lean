import Proofs.symplectic_block_matrix_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

variable {g₁ r₁ g r : ℕ}

@[simp] theorem sum_inl_castAdd_eq_castAdd_castAdd (i : Fin g₁) : box_add_rearrangement g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [box_add_rearrangement, Equiv.sumSumSumComm]
@[simp] theorem sum_inl_natAdd_eq_natAdd_castAdd (j : Fin r₁) : box_add_rearrangement g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [box_add_rearrangement, Equiv.sumSumSumComm]
@[simp] theorem sum_inr_castAdd_eq_castAdd_natAdd (i : Fin g) : box_add_rearrangement g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [box_add_rearrangement, Equiv.sumSumSumComm]
@[simp] theorem sum_inr_natAdd_eq_natAdd_natAdd (j : Fin r) : box_add_rearrangement g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [box_add_rearrangement, Equiv.sumSumSumComm]

theorem blockMatrix_equiv_fromBlocks (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (a b) :
    combine_integrals s T (box_add_rearrangement g₁ r₁ g r a) (box_add_rearrangement g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [combine_integrals, reindex_apply]

end theta_series_lie_algebra.LT.block_matrix_bilinear
