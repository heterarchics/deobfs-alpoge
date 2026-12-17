module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal

open Matrix

def matrix_column_swap {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem exists_column_replacement_nonzero_det {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra kernel_nonzero
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact kernel_nonzero ⟨j, hj⟩
  have height_bound_bilinear : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have house_zero_eq_zero_house_function_and_theta_polynomials := det_eq_zero_of_row_eq_zero k height_bound_bilinear
  rw [det_mul, det_adjugate] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact mul_ne_zero (pow_ne_zero _ hA) hM house_zero_eq_zero_house_function_and_theta_polynomials

theorem det_zero_when_col_replaced_by_duplicate {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (frame_derivative_formula : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, frame_derivative_formula]

theorem perm_exists_nonvanishing_minor {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (matrix_column_swap M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : matrix_column_swap M N 1 0 = N := by
      ext a i
      simp [matrix_column_swap]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let ceil_t_pow : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have degree_le_2 : (ceil_t_pow : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := exists_column_replacement_nonzero_det (matrix_column_swap M N π k) M (hπ k le_rfl) hM ceil_t_pow
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have main_conjunction_third_group_holds : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine det_zero_when_col_replaced_by_duplicate _ ceil_t_pow m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [matrix_column_swap, hlt, hm]
    have h_c_prime_3 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap ceil_t_pow m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap ceil_t_pow m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : matrix_column_swap M N (π * Equiv.swap ceil_t_pow m) k' = matrix_column_swap M N π k' := by
        ext a i
        simp only [matrix_column_swap, of_apply]
        split_ifs with h
        · rw [h_c_prime_3 i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : matrix_column_swap M N (π * Equiv.swap ceil_t_pow m) (k + 1) =
          (matrix_column_swap M N π k).updateCol ceil_t_pow fun a => M a j := by
        ext a i
        by_cases hi : i = ceil_t_pow
        · subst hi
          simp [matrix_column_swap, degree_le_2, hm]
        · rw [updateCol_ne hi]
          simp only [matrix_column_swap, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, h_c_prime_3 i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem matrix_permutation_nonsingular_polynomial_eliminability_2 : matrix_permutation_nonsingular_polynomial_eliminability_3 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := perm_exists_nonvanishing_minor M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (matrix_column_swap M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : matrix_column_swap M N π k = matrix_column_swap M N π s := by
      ext a i
      simp [matrix_column_swap, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end bounded_height_framework.V.integral_over_ideal
