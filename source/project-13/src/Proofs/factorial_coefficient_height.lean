import Proofs.poly_map_commute_ops
import Proofs.polynomial_height_bounds
import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace bounded_height_framework.One
namespace divisibility_height_bounds_2
open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height height_bounds

theorem coeff_X_2 (D d : ℕ) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D 0 (3 * d + 2) ((monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (3 * d + 2) Q := by
    refine height_le_mono (g := 2 * d + 1) (by omega) (grade_additivity_sum (g := 2 * d)
      (height_le_mono (g := d * 1) (by omega) ?_)
      (height_le_mono (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (sum_polynomial_norm_height_bounds _ _ fun j _ => ?_)))
    · exact height_bound_pow (height_variable_polynomial_height_bounds_3 (σ := Option (Fin d)) none) d
    · exact height_le_mono (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (valuation_mul_mem (height_variable_polynomial_height_bounds_3 _) (height_bound_pow (height_variable_polynomial_height_bounds_3 _) _))
  have is_unit_preserved_under_ring_map : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_option_equiv hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_preserved_under_ring_map, coeff_map]

theorem coeff_comp_x (D d : ℕ) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D 0 (3 * d + 2) (((-1) ^ d *
        (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact grade_additivity_sum (height_C_polynomial_l1_norm_height (by norm_num)) (height_bound_neg (height_variable_polynomial_height_bounds_3 _))
  have hQ : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (3 * d + 2) Q := by
    refine height_le_mono (g := 0 + (3 * d + 2)) (by omega)
        (valuation_mul_mem (g := 0) (height_C_polynomial_l1_norm_height (by simp)) ?_)
    refine grade_additivity_sum (g := 3 * d + 1) (height_le_mono (g := d * 2) (by omega) ?_)
      (height_le_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (sum_polynomial_norm_height_bounds _ _ fun j _ => ?_))
    · exact height_bound_pow h1 d
    · exact height_le_mono (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (valuation_mul_mem (height_variable_polynomial_height_bounds_3 _) (height_bound_pow h1 _))
  have is_unit_preserved_under_ring_map : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_option_equiv hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_preserved_under_ring_map, coeff_map]

theorem existence_bounded_integer_poly {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent b F) :
    bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.choice_admissibility 2 b F := h

theorem thirteen_pow_le_factorial_sq_factorial_inequality_bounds (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_inequality_bound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
      degree_factorial_bound d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have reduction_coordinate_height_dichotomy : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq_factorial_inequality_bounds d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end divisibility_height_bounds_2

open divisibility_height_bounds_2 height_bounds bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height in
theorem main_height_bound_with_integrality : divisibility_height_bounds_2 := by
  refine ⟨fun R S _ _ _ _ φ d t => commutes_with_map.commutes_with_tuple_map_op_b φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨commutes_with_map.length_bound _, fun f hf =>
    ⟨total_degree_bounds.determinant_expansion_total_degree d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      divisibility_condition_def_height_bound_divisibility d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, reversed_hasse_list, List.mem_append] at hf
    rcases hf with hf | hf
    · exact subresultant_chain_height_bound hD0 d 0 _ _ dvd_rfl (total_degree_bounds.determinant_of_variables_degree d).1 (by simp)
        (coeff_X_2 _ d) f hf
    · exact subresultant_chain_height_bound hD0 d 0 _ _ dvd_rfl (total_degree_bounds.alternating_composition_degree_bound d).1 (by simp)
        (coeff_comp_x _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.height_shift_x ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, existence_bounded_integer_poly (height_le_mono (factorial_inequality_bound d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.One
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

theorem charpoly_algebraic_action_product : charpoly_of_algebraic_eval := by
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
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (subdiagonal_shift_matrix a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_diag hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_diag hL h).2]
  simp [subdiagonal_shift_matrix]

end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.One
open Polynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

namespace vandermonde_dual_numbers

theorem vandermonde_monic_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (monic_poly_from_coeffs_hensel_lift_main_2 t).Monic ∧ (monic_poly_from_coeffs_hensel_lift_main_2 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monic_poly_from_coeffs_hensel_lift_main_2, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem vandermonde_map_ring_hom_vandermonde_dual_numbers {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (monic_poly_from_coeffs_hensel_lift_main_2 t).map f = monic_poly_from_coeffs_hensel_lift_main_2 (fun l => f (t l)) := by
  simp [monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_sum]

theorem basis_matrix_factorization {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_nonsingular_vandermonde_charpoly_embeddings {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem charpoly_lmul_factors {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_nonsingular_vandermonde_charpoly_embeddings σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← basis_matrix_factorization (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

theorem roots_of_split_product {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem filter_card_eq_multiset_count {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem multiset_map_eq_implies_permutation {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, filter_card_eq_multiset_count, filter_card_eq_multiset_count, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def ideal_all_coeffs (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem triv_sq_zero_ext_power_series_truncation {L : Type} [CommRing L] (f : PowerSeries L) :
    ideal_all_coeffs L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem dual_number_eval_snd {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem dual_number_inr_eq_eps_mul_inl {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end vandermonde_dual_numbers

end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial NumberField bounded_height_framework.One bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def absolute_value_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end
