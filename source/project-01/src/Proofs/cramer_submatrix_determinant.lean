import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open Matrix

namespace cramer_rule_submatrix

variable {L ι : Type} {n : ℕ}

theorem submatrix_update_row_eq (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_submatrix_det [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι) (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrix_update_row_eq]

theorem cramer_expansion_formula [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_submatrix_det] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end cramer_rule_submatrix

theorem maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 : cramer_rule_submatrix := by
  intro L ι _ _ _ w n M ⟨τ₀, h_tau0_nonneg⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have det_bound_divisibility : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_tau0_nonneg (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, det_bound_divisibility, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, cramer_rule_submatrix.cramer_expansion_formula M τ det_bound_divisibility l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos det_bound_divisibility)).mpr (hτ _)

end bounded_height_framework_2.witt_vector_valuation_filtration
