import Proofs.schneider_transcendence_height
import Proofs.log_height_bounds_3
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.algebraic_integer_height_bounds

private noncomputable def vandermonde_matrix_inl_vars (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def vandermonde_inl_determinant (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (vandermonde_matrix_inl_vars n).det

private noncomputable def vandermonde_inl_col_replaced_det (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((vandermonde_matrix_inl_vars n).updateCol j fun k => X (Sum.inr k)).det

private theorem det_update_col_mulVec_algebraic_integer_height_bounds {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem aeval_vandermonde_inl_det {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (vandermonde_inl_determinant n) = (Matrix.vandermonde r).det := by
  rw [vandermonde_inl_determinant, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [vandermonde_matrix_inl_vars, Matrix.vandermonde_apply]

private theorem aeval_vandermonde_col_replaced_det {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (vandermonde_inl_col_replaced_det n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [vandermonde_inl_col_replaced_det, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [vandermonde_matrix_inl_vars, hk, Matrix.vandermonde_apply]

theorem height_bound_vandermonde_interpolation (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨wronskian_integrality_conditions, analytic_functions_and_graded_rings, h_one_le_pow_3, hD⟩ := valuation_height_transcendence.mv_polynomial_aeval_height_bound (vandermonde_inl_determinant n)
  choose height_bound_4 EN h_nonneg_12 hN using fun j : Fin n => valuation_height_transcendence.mv_polynomial_aeval_height_bound (vandermonde_inl_col_replaced_det n j)
  refine ⟨wronskian_integrality_conditions + ∑ j, |height_bound_4 j|, analytic_functions_and_graded_rings + ∑ j, EN j, add_nonneg h_one_le_pow_3 (Finset.sum_nonneg fun j _ => h_nonneg_12 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have det_bound_divisibility : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (vandermonde_inl_col_replaced_det n j) * (aeval (Sum.elim r s) (vandermonde_inl_determinant n))⁻¹ := by
    rw [aeval_vandermonde_col_replaced_det, aeval_vandermonde_inl_det, det_update_col_mulVec_algebraic_integer_height_bounds _ γ s hmul j]
    field_simp
  have h1 : height_bound_4 j ≤ ∑ i, |height_bound_4 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (height_bound_4 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => h_nonneg_12 i) (Finset.mem_univ j)
  have h_const_apply : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have h_witness_32 := hN j E (Sum.elim r s)
  have h_deriv_bound_6 := hD E (Sum.elim r s)
  rw [hsum] at h_witness_32 h_deriv_bound_6
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 h_const_apply, mul_le_mul_of_nonneg_right h2 hS]

end bounded_height_framework.schneider_transcendence_height.algebraic_integer_height_bounds
