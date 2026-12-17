module
public import Proofs.cross_ratio_equivalence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

namespace gl2_matrix_properties

variable {F : Type} [Field F] {δ : ℕ}

theorem gl_conj_iterate_commute {f g : homogeneous_form_data F δ} {M : GL (Fin 2) F} (h : f.frobenius_data_unitary_approximation_setup g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem det_scales_symplectic_form (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    differential_resultant_numerator (A.mulVec u) (A.mulVec v) = A.det * differential_resultant_numerator u v := by
  simp only [differential_resultant_numerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem gl_mulvec_injective (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem gl_det_ne_zero (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end gl2_matrix_properties

open gl2_matrix_properties in
theorem gl2_instance : gl2_matrix_properties := by
  intro F _ δ f g M h x
  unfold homogeneous_form_data.has_degenerate_orbit
  simp only [gl_conj_iterate_commute h, det_scales_symplectic_form, mul_eq_zero, gl_det_ne_zero M, false_or, ne_eq,
    gl_mulvec_injective]

end bounded_height_framework.height_conjectures_and_cross_ratio
