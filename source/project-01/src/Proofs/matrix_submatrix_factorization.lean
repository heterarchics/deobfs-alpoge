module
public import Proofs.matrix_det_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.main_sieve_estimate.matrix_factorization
open Matrix Module

namespace nonsingular_submatrix_properties

variable {F ι β : Type} [Field F]

theorem full_rank_matrix_has_nonsingular_submatrix [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, h_deformation, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (h_deformation.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_ring_extension : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp h_ring_extension)).ne_zero

theorem nonzero_det_implies_injective [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra kernel_nonzero
  exact hf (det_zero_of_row_eq kernel_nonzero (by ext l; simp [hjk]))

theorem matrix_mul_inv_entry_formula [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem abs_val_entry_bound_by_max_det [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (kernel_nonzero : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have homogeneous_poly_norm_bound_variety_ideal_tools : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [matrix_mul_inv_entry_formula, map_div₀, homogeneous_poly_norm_bound_variety_ideal_tools, div_le_one (w.pos kernel_nonzero)]
  exact hmax _

end nonsingular_submatrix_properties

open nonsingular_submatrix_properties in
theorem matrix_factorization_main_result : nonsingular_submatrix_properties := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := full_rank_matrix_has_nonsingular_submatrix A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have kernel_nonzero : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, nonzero_det_implies_injective A f kernel_nonzero⟩, A * (A.submatrix f id)⁻¹, kernel_nonzero, ?_,
    abs_val_entry_bound_by_max_det w A f hf kernel_nonzero⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr kernel_nonzero), Matrix.mul_one]

end bounded_height_framework_2.V.height_bound_roth_theorem.main_sieve_estimate.matrix_factorization
