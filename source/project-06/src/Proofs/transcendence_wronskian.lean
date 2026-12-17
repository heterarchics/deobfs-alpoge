module
public import Proofs.height_bound_auxiliary
public import Proofs.derivation_transcendence_basis_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem transcendence_basis_pair_nonzero (P : Pair) {w : Fin P.n → P.K}
    (hw : IsTranscendenceBasis ℚ w) : P.determinant_ratio w ≠ 0 := by
  classical
  have hw0 : ∀ i, w i ≠ 0 := fun i => hw.1.ne_zero i
  set A : Matrix (Fin P.n) (Fin P.n) P.K := Matrix.of fun i j => P.shift_deriv j (w i) with hA
  have hsplit : (Matrix.of fun i j => P.shift_deriv j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * A := by
    ext i j
    simp [hA, Matrix.diagonal_mul, div_eq_inv_mul]
  have hsurj : Function.Surjective A.mulVec := by
    intro v
    obtain ⟨D, hD⟩ := bounded_height_framework.V.homogeneous_aeval_and_localization.derivation_on_transcendence_basis_homogeneous_aeval_and_localization hw v
    refine ⟨P.shift_deriv.repr D, funext fun i => ?_⟩
    have h := congrArg (fun E : Derivation ℚ P.K P.K => E (w i)) (P.shift_deriv.sum_repr D)
    have key : ∀ (t : Finset (Fin P.n)) (f : Fin P.n → Derivation ℚ P.K P.K),
        (∑ j ∈ t, f j) (w i) = ∑ j ∈ t, f j (w i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    simp only [key, Derivation.smul_apply, smul_eq_mul] at h
    rw [← hD i, ← h]
    simp [Matrix.mulVec, dotProduct, hA, mul_comm]
  have det_bound_divisibility : A.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_surjective_iff_isUnit.1 hsurj) |>.ne_zero
  unfold Pair.determinant_ratio
  rw [hsplit, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hw0 i)) det_bound_divisibility

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
