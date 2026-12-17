import Proofs.hasse_derivative_lift

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open Polynomial

variable {R : Type} [CommRing R]

private def extend_fin_to_nat_hensel_lift_main_2 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def product_linear_factors_hensel_lift_main_2 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (extend_fin_to_nat_hensel_lift_main_2 a i))

private theorem product_linear_factors_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    product_linear_factors_hensel_lift_main_2 a (k + 1) = product_linear_factors_hensel_lift_main_2 a k * (X - C (extend_fin_to_nat_hensel_lift_main_2 a k)) :=
  Finset.prod_range_succ _ _

private theorem monic_prod_linear_factors {n : ℕ} (a : Fin n → R) (k : ℕ) : (product_linear_factors_hensel_lift_main_2 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_degree_prod_linear_factors_hensel_lift_main_2 [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (product_linear_factors_hensel_lift_main_2 a k).natDegree = k := by
  rw [product_linear_factors_hensel_lift_main_2, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem charpoly_eq_prod_linear {n : ℕ} (a : Fin n → R) : product_linear_factors_hensel_lift_main_2 a n = ∏ i,
    (X - C (a i)) := by
  rw [product_linear_factors_hensel_lift_main_2, ← Fin.prod_univ_eq_prod_range]
  simp [extend_fin_to_nat_hensel_lift_main_2]

private def companion_matrix_hensel_lift_main_2_2 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (product_linear_factors_hensel_lift_main_2 a k).coeff i

private def subdiagonal_shift_matrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem discriminant_is_unit_hensel_lift_transcendence [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (companion_matrix_hensel_lift_main_2_2 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => product_linear_factors_hensel_lift_main_2 a k)
    fun k => (nat_degree_prod_linear_factors_hensel_lift_main_2 a k).le
  rw [Matrix.isUnit_iff_isUnit_det, companion_matrix_hensel_lift_main_2_2, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (product_linear_factors_hensel_lift_main_2 a k).coeff k = 1 := fun k => by
    have := (monic_prod_linear_factors a k).coeff_natDegree
    rwa [nat_degree_prod_linear_factors_hensel_lift_main_2] at this
  simp [hd]

private theorem matrix_poly_coeff_identity {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, companion_matrix_hensel_lift_main_2_3 n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [companion_matrix_hensel_lift_main_2_3, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have kernel_nonzero : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [kernel_nonzero, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem companion_intertwining [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    companion_matrix_hensel_lift_main_2_3 n (∏ i, (X - C (a i))) * companion_matrix_hensel_lift_main_2_2 a = companion_matrix_hensel_lift_main_2_2 a * subdiagonal_shift_matrix a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [companion_matrix_hensel_lift_main_2_2, Matrix.of_apply]
  rw [matrix_poly_coeff_identity]
  have hsplit : ∀ j : Fin n, (product_linear_factors_hensel_lift_main_2 a j).coeff i * subdiagonal_shift_matrix a j k =
      (if j = k then (product_linear_factors_hensel_lift_main_2 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (product_linear_factors_hensel_lift_main_2 a j).coeff i else 0) := fun j => by
    simp only [subdiagonal_shift_matrix, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : extend_fin_to_nat_hensel_lift_main_2 a k = a k := by simp [extend_fin_to_nat_hensel_lift_main_2]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (product_linear_factors_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← charpoly_eq_prod_linear, mul_comm (product_linear_factors_hensel_lift_main_2 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (product_linear_factors_hensel_lift_main_2 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_prod_linear_factors_hensel_lift_main_2]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (product_linear_factors_hensel_lift_main_2 a k).coeff    (n - 1) = 1 := by
      have := (monic_prod_linear_factors a k).coeff_natDegree
      rw [nat_degree_prod_linear_factors_hensel_lift_main_2] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (product_linear_factors_hensel_lift_main_2 a) hn, hsucc]; ring

private theorem lower_triangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [lower_triangular_mul_diag ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem intertwining_aeval_hensel_lift_transcendence {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem characteristic_polynomial_of_eval_product_factorization : characteristic_polynomial_factorization := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := discriminant_is_unit_hensel_lift_transcendence a
  have hL : (subdiagonal_shift_matrix a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have j_lt_k : j < k := hjk
    have h1 : j ≠ k := j_lt_k.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := j_lt_k; omega
    simp [subdiagonal_shift_matrix, h1, h2]
  have hconj : aeval (companion_matrix_hensel_lift_main_2_3 n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (subdiagonal_shift_matrix a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← intertwining_aeval_hensel_lift_transcendence (companion_intertwining a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (subdiagonal_shift_matrix a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_diag hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_diag hL h).2]
  simp [subdiagonal_shift_matrix]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
