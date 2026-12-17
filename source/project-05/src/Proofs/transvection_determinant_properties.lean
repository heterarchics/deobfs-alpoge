module
public import Proofs.homogeneous_ideal_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem subst_mul_composition_sigma_ideal_homogeneous_decomposition (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem subst_one_id_sigma_ideal_homogeneous_decomposition (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev det_power_def (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (subst_linear_map G N)

private theorem det_power_mul (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    det_power_def (G * H) N = det_power_def G N * det_power_def H N := by
  have h : subst_linear_map (G * H) N = (subst_linear_map H N).comp (subst_linear_map G N) := by
    ext q
    simp [subst_linear_map, subst_mul_composition_sigma_ideal_homogeneous_decomposition]
  rw [det_power_def, h, LinearMap.det_comp, mul_comm]

theorem matrix_pow_one_eq_one (N : ℕ) : det_power_def (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : subst_linear_map (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [subst_linear_map, subst_one_id_sigma_ideal_homogeneous_decomposition]
  rw [det_power_def, h, LinearMap.det_id]

theorem conjugate_transvection_doubles [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem transvection_determinant_is_one : transvection_determinant_one := by
  intro K _ _ n N i j c hij
  set x := det_power_def (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : det_power_def (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), det_power_mul]
    have h2 : det_power_def (Matrix.transvection i j (c + c)) N = x := by
      rw [← conjugate_transvection_doubles hij, det_power_mul, det_power_mul, mul_right_comm,
        ← det_power_mul, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, matrix_pow_one_eq_one, one_mul]
    rw [← h1, h2]
  have kernel_nonzero : x ≠ 0 := by
    intro h0
    have h := det_power_mul (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, matrix_pow_one_eq_one,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ kernel_nonzero (by rw [hsq, mul_one])

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
