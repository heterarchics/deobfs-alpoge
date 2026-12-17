import Proofs.derivation_height_bundle

namespace bounded_height_framework.height_conjecture_bundle

open Matrix

namespace matrix_det_block_formula

variable {F : Type} [Field F] {m s : ℕ}

lemma natAdd_ne_castAdd_determinant_row_operations (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def bad_prime_set (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma smul_sum_decompose (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, bad_prime_set k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [bad_prime_set, ite_smul, Finset.sum_ite_eq']

lemma std_basis_vec_at_k_is_one (k : Fin m) (c : Fin s → F) : bad_prime_set k c (Fin.castAdd s k) = 1 := by
  simp [bad_prime_set]

lemma det_row_add_scalar_preserves (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← smul_sum_decompose, det_updateRow_sum, std_basis_vec_at_k_is_one, one_smul]

lemma det_zero_row_expansion {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end matrix_det_block_formula

open matrix_det_block_formula in
theorem block_matrix_determinant_formula : matrix_det_block_formula := by
  intro F _ m s k d M c hd height_bound_bilinear
  set pair_eliminate := Fin.castAdd s k
  set M' := M.updateRow pair_eliminate (M pair_eliminate + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = pair_eliminate
    · subst hr
      have kernel_nonzero : pair_eliminate ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, kernel_nonzero,
        if_false]
      simp [natAdd_ne_castAdd_determinant_row_operations]
    · simp [M', updateRow_ne hr, hd i hi]
  have h_off_diag_zero : ∀ j, j ≠ pair_eliminate → M' pair_eliminate j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using height_bound_bilinear b
  have degree_le_2 : M' pair_eliminate pair_eliminate = M pair_eliminate pair_eliminate + ∑ a, c a * M (Fin.natAdd m a) pair_eliminate := by
    simp [M', Finset.sum_apply]
  rw [← det_row_add_scalar_preserves k c M, det_zero_row_expansion M' pair_eliminate h_off_diag_zero, degree_le_2]
  set M'' := M'.updateCol pair_eliminate (Pi.single pair_eliminate 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, pair_eliminate, Pi.single_apply, natAdd_ne_castAdd_determinant_row_operations]
    · have kernel_nonzero : Fin.castAdd s i ≠ pair_eliminate := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne kernel_nonzero, hcol i hi, natAdd_ne_castAdd_determinant_row_operations]
  have hd_one_one : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, pair_eliminate, Pi.single_apply, hr, diagonal_apply]
    · have kernel_nonzero : Fin.castAdd s i ≠ pair_eliminate := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne kernel_nonzero, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne kernel_nonzero, hcol i hi, diagonal_apply, hr]
  have blocks_eq : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ pair_eliminate := natAdd_ne_castAdd_determinant_row_operations _ _
    have ha : Fin.natAdd m a ≠ pair_eliminate := natAdd_ne_castAdd_determinant_row_operations _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, hd_one_one, blocks_eq, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end bounded_height_framework.height_conjecture_bundle
