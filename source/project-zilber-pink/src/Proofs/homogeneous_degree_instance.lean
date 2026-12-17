import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator

open InnerProductSpace Module

theorem homogeneous_degree_condition_instance : general_block_matrix := by
  intro r v β hβ
  classical
  let f : Fin r → EuclideanSpace ℂ (Fin r) := fun i => WithLp.toLp 2 (v i)
  have hr : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = Fintype.card (Fin r) := by simp
  let e := gramSchmidtOrthonormalBasis hr f
  let s := EuclideanSpace.basisFun (Fin r) ℂ
  have opaque_X_property_from_group_data : ∀ j i, inner ℂ (e j) (f i) = ∑ a, (starRingEnd ℂ) (e j a) * v i a := by
    intro j i
    simp [PiLp.inner_apply, f, mul_comm]
  have differentiability_of_matrix_determinant : (Matrix.of v).det = s.toBasis.det f := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have hsplit : s.toBasis.det f = s.toBasis.det e.toBasis * e.toBasis.det f := by
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
      Basis.toMatrix_mul_toMatrix]
  have hunit : ‖s.toBasis.det e.toBasis‖ = 1 := by
    rw [OrthonormalBasis.coe_toBasis]
    exact s.det_to_matrix_orthonormalBasis e
  have hfac : ∀ j, ‖inner ℂ (e j) (f j)‖ ≤ β j := by
    intro j
    rw [opaque_X_property_from_group_data]
    refine hβ j (fun a => (starRingEnd ℂ) (e j a)) (fun a => ?_) (fun i hij => ?_)
    · rw [RCLike.norm_conj]
      calc ‖e j a‖ ≤ ‖e j‖ := PiLp.norm_apply_le (e j) a
        _ = 1 := e.orthonormal.1 j
    · rw [← opaque_X_property_from_group_data]
      exact gramSchmidtOrthonormalBasis_inv_triangular hr f hij
  rw [differentiability_of_matrix_determinant, hsplit, norm_mul, hunit, one_mul, gramSchmidtOrthonormalBasis_det, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hfac j)

end bilinear_form_shift_operator
