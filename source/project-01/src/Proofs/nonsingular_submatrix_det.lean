import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open Matrix

namespace nonsingular_submatrix_existence
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem det_nonzero_from_nonsingular_block (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = scaled_matrix_by_vector d.x V * C) :
    ((d.extend_derivations_to_adjoin finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have h_claim : ((d.extend_derivations_to_adjoin finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, hν, scaled_matrix_by_vector, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin]
    · simp [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin]
    · simp [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_claim, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem det_nonzero_step_down_index (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.extend_derivations_to_adjoin π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.extend_derivations_to_adjoin π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.extend_derivations_to_adjoin π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.extend_derivations_to_adjoin (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end nonsingular_submatrix_existence

open nonsingular_submatrix_existence in
theorem nonsingular_submatrix_existence_main : nonsingular_submatrix_existence := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.extend_derivations_to_adjoin π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using det_nonzero_from_nonsingular_block d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact det_nonzero_step_down_index d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end bounded_height_framework_2.witt_vector_valuation_filtration
