module
public import Proofs.qexp_companion_matrix

@[expose] public section
namespace valuation_height_bounds_4

private theorem vandermonde_times_power_matrix_identity {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (boolean_component_weight : ∀ j, v j ^ l = t) :
    Matrix.vandermonde v * companion_matrix_valuation_height_bounds_5 l t = Matrix.diagonal v * Matrix.vandermonde v := by
  ext j i
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, companion_matrix_valuation_height_bounds_5, Matrix.of_apply]
  by_cases h : (i : ℕ) + 1 < l
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro s _ hs
      have h1 : (s : ℕ) ≠ i + 1 := fun e => hs (Fin.ext e)
      have h2 : (i : ℕ) + 1 ≠ l := by omega
      simp [h1, h2]
    · simp
  · have zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) + 1 = l := by omega
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · simp [zero_set_degree_bound_degree_bounds_and_linear_dependence, boolean_component_weight, hl.ne]
    · intro s _ hs
      have h1 : (s : ℕ) ≠ 0 := fun e =>   hs (Fin.ext e)
      have h2 : (s : ℕ) ≠ i + 1 := by     omega
      simp [h1, h2]
    · simp

private theorem vandermonde_power_matrix_iterated {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (boolean_component_weight : ∀ j, v j ^ l = t) (n : ℕ) :
    Matrix.vandermonde v * companion_matrix_valuation_height_bounds_5 l t ^ n = Matrix.diagonal v ^ n * Matrix.vandermonde v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_times_power_matrix_identity hl v t boolean_component_weight, ← mul_assoc,
      ← pow_succ]

theorem charpoly_of_rooted_polynomial_product {R : Type*} [CommRing R] [Algebra ℂ R] {l : ℕ}
    (hl : 0 < l) {x : ℂ} (hx : x ≠ 0) (g : Fin l → R) :
    ∏ j : Fin l, (Polynomial.X - Polynomial.C (∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x) ^ (r : ℕ) • g r)) =
    (det_matrix_from_remainders l (algebraMap ℂ R (x ^ l)) g).charpoly := by
  classical
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / l) with h_omega_def
  have hω : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hl.ne'
  set y : Fin l → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x with hy
  have h_y_j_formula : ∀ j : Fin l, y j = ω ^ (j : ℕ) * x := by
    intro j
    simp only [hy, h_omega_def, ← Complex.exp_nat_mul]
    congr 2
    ring
  have opaque_theorem_in_namespace_Y : ∀ j, y j ^ l = x ^ l := by
    intro j
    rw [h_y_j_formula, mul_pow, ← pow_mul, mul_comm (j : ℕ) l, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hinj : Function.Injective y := by
    intro i j h
    rw [h_y_j_formula, h_y_j_formula] at h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx h))
  set v : Fin l → R := fun j => algebraMap ℂ R (y j) with v_def_x
  have boolean_component_weight : ∀ j, v j ^ l = algebraMap ℂ R (x ^ l) := by
    intro j
    simp only [v_def_x, ← map_pow, opaque_theorem_in_namespace_Y]
  have hW : Matrix.vandermonde v = (algebraMap ℂ R).mapMatrix (Matrix.vandermonde y) := by
    ext i j
    simp [v_def_x, Matrix.vandermonde_apply, map_pow]
  have det_bound_divisibility : IsUnit (Matrix.vandermonde v).det := by
    rw [hW, ← RingHom.map_det]
    exact (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)).map _
  set d : Fin l → R := fun j => ∑ r : Fin l, y j ^ (r : ℕ) • g r with hd
  have hD : Matrix.vandermonde v * det_matrix_from_remainders l (algebraMap ℂ R (x ^ l)) g =
      Matrix.diagonal d * Matrix.vandermonde v := by
    rw [det_matrix_from_remainders, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, vandermonde_power_matrix_iterated hl v _ boolean_component_weight, Matrix.diagonal_pow,
      ← Matrix.smul_mul]
    rw [← Finset.sum_mul]
    congr 1
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp [hd, v_def_x, Algebra.smul_def, map_pow, mul_comm]
    · simp
  have hN : det_matrix_from_remainders l (algebraMap ℂ R (x ^ l)) g =
      (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
    calc det_matrix_from_remainders l (algebraMap ℂ R (x ^ l)) g
        = (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v *
            det_matrix_from_remainders l (algebraMap ℂ R (x ^ l)) g := by
          rw [Matrix.nonsing_inv_mul _ det_bound_divisibility, one_mul]
      _ = (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
          rw [mul_assoc, hD, ← mul_assoc]
  have hconj := Matrix.charpoly_units_conj' ((Matrix.isUnit_iff_isUnit_det _).mpr det_bound_divisibility).unit
    (Matrix.diagonal d)
  rw [IsUnit.unit_spec] at hconj
  rw [hN, hconj, Matrix.charpoly_diagonal]

end valuation_height_bounds_4
