module
public import Proofs.cross_ratio_equivalence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

namespace existence_of_equiv_transform

variable {F : Type} [Field F]

def linear_mv_polynomial (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) : MvPolynomial (Fin 2) F :=
  ∑ k, C (B i k) * X k

theorem linear_form_is_homogeneous_degree_1 (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) :
    (linear_mv_polynomial B i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C (Fin 2) (B i k)).mul (isHomogeneous_X F k)

theorem aeval_linear_form_equals_matrix_mul_vec {R : Type} [CommRing R] [Algebra F R] (B : Matrix (Fin 2) (Fin 2) F)
    (x : Fin 2 → R) (i : Fin 2) :
    aeval x (linear_mv_polynomial B i) = ((B.map (algebraMap F R)).mulVec x) i := by
  simp [linear_mv_polynomial, Matrix.mulVec, dotProduct, Matrix.map_apply]

def matrix_poly_transform (A B : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 → MvPolynomial (Fin 2) F) (e : Fin 2) :
    MvPolynomial (Fin 2) F :=
  ∑ j, C (A e j) * bind₁ (linear_mv_polynomial B) (p j)

theorem matrix_poly_transform_is_homogeneous {δ : ℕ} (A B : Matrix (Fin 2) (Fin 2) F)
    {p : Fin 2 → MvPolynomial (Fin 2) F} (hp : ∀ j, (p j).IsHomogeneous δ) (e : Fin 2) :
    (matrix_poly_transform A B p e).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h : (bind₁ (linear_mv_polynomial B) (p j)).IsHomogeneous (1 * δ) :=
    (hp j).aeval _ (linear_form_is_homogeneous_degree_1 B)
  simpa using (isHomogeneous_C (Fin 2) (A e j)).mul h

theorem matrix_poly_transform_eval_eq {R : Type} [CommRing R] [Algebra F R] (A B : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 → MvPolynomial (Fin 2) F) (y : Fin 2 → R) :
    (fun e => aeval y (matrix_poly_transform A B p e)) =
      (A.map (algebraMap F R)).mulVec (fun j => aeval ((B.map (algebraMap F R)).mulVec y) (p j)) := by
  funext e
  simp only [matrix_poly_transform, map_sum, map_mul, aeval_C, aeval_bind₁, aeval_linear_form_equals_matrix_mul_vec, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  rfl

end existence_of_equiv_transform

open existence_of_equiv_transform in
theorem is_height_conjectures_and_cross_ratio : existence_of_equiv_transform := by
  intro F _ δ f M
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F) with hA
  set B : Matrix (Fin 2) (Fin 2) F := ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hAB : A * B = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  refine ⟨⟨matrix_poly_transform A B f.form, matrix_poly_transform_is_homogeneous A B f.homogeneous, fun y hy => ?_⟩, fun x => ?_⟩
  · set φ := algebraMap F (AlgebraicClosure F)
    have boolean_component_weight : (A.map φ).mulVec (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      rw [← matrix_poly_transform_eval_eq]
      exact funext hy
    have hz : (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      have := congrArg (B.map φ).mulVec boolean_component_weight
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ φ.map_zero φ.map_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have eval_ne_zero := f.coprime _ (fun j => congrFun hz j)
    have := congrArg (A.map φ).mulVec eval_ne_zero
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have h := matrix_poly_transform_eval_eq (R := F) A B f.form (A.mulVec x)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
    rw [← hA]
    show (fun e => eval (A.mulVec x) (matrix_poly_transform A B f.form e)) = A.mulVec (fun j => eval x (f.form j))
    exact h

end bounded_height_framework.height_conjectures_and_cross_ratio
