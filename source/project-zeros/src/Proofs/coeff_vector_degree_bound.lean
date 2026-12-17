module
public import Proofs.step_function_matrix_poly

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
variable {A : Type} [CommRing A]

def polynomial_logarithmic_cost_expression (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem poly_eq_coeff_sum {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if n = i then f.coeff i else 0), Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact (coeff_eq_zero_of_degree_lt
      (hf.trans_le (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)))).symm

theorem product_degree_bound_charpoly_coeff_vector_truncation_4 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  by_cases h0 : f = 0
  · simp [h0]
  have hfe : f.natDegree < e := (natDegree_lt_iff_degree_lt h0).2 hf
  have h : (q * f).natDegree < e + m := natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem pow_X_degree_lt {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.isLt)

theorem matrix_vec_mul_poly_product (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations q e e' *ᵥ polynomial_logarithmic_cost_expression e f = polynomial_logarithmic_cost_expression e' (q * f) := by
  funext r
  conv_rhs => rw [← poly_eq_coeff_sum hf]
  simp only [mulVec, dotProduct, poly_coeff_matrix_matrix_step_filtration_foundations, polynomial_logarithmic_cost_expression, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem matrix_column_poly_degree_le_one (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (matrix_row_to_poly g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem matrix_entry_polynomial_power_degree_bound (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (matrix_row_to_poly g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (matrix_column_poly_degree_le_one g i)

theorem monomial_product_degree_lt (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).degree < e := by
  have h0 := matrix_entry_polynomial_power_degree_bound g 0 j
  have h1 := matrix_entry_polynomial_power_degree_bound g 1 (e - 1 - j)
  have hj := j.isLt
  have h : (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).natDegree < e :=
    natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem coeff_vector_surjective_charpoly_coeff_vector_truncation_3 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = polynomial_logarithmic_cost_expression e f := by
  refine ⟨∑ i : Fin e, C (x i) * X ^ (i : ℕ), degree_sum_fin_lt x, funext fun i => ?_⟩
  simp [polynomial_logarithmic_cost_expression, Fin.val_inj]

theorem injective_charpoly_coeff_vector_truncation {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : polynomial_logarithmic_cost_expression e f = polynomial_logarithmic_cost_expression e f') : f = f' := by
  rw [← poly_eq_coeff_sum hf, ← poly_eq_coeff_sum hf']
  exact Finset.sum_congr rfl fun i _ => by rw [show f.coeff i = f'.coeff i from congrFun h i]

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem val_expansion_charpoly_coeff_vector_truncation (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i) (d + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.1 ^ i * p.2 ^ j * f.coeff i)]
  simp only [val, homogenize, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun kl _ => ?_
  simp [Finsupp.prod_pow, Fin.prod_univ_two]
  ring

theorem val_mul_product (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  simp only [val, homogenize_mul _ _ h h', map_mul]

theorem val_row_linear (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (matrix_row_to_poly g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [val_expansion_charpoly_coeff_vector_truncation, matrix_row_to_poly, Fin.sum_univ_two, coeff_X, coeff_C]
  ring

theorem val_row_power (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (matrix_row_to_poly g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [val_expansion_charpoly_coeff_vector_truncation]
  | succ n ih =>
    rw [pow_succ, val_mul_product p (matrix_entry_polynomial_power_degree_bound g i n) (matrix_column_poly_degree_le_one g i), ih, val_row_linear, pow_succ]

theorem row_map_commute {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (matrix_row_to_poly g i).map φ = matrix_row_to_poly (g.map φ) i := by
  simp [matrix_row_to_poly]

theorem matrix_fn_commutes_with_map {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrix_from_poly_coeffs g e).map φ = matrix_from_poly_coeffs (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, matrix_from_poly_coeffs, ← row_map_commute, ← Polynomial.map_pow, ← Polynomial.map_mul,
    Polynomial.coeff_map]

theorem matrix_map_vec_mul (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : row_vector_from_pair p e * matrix_from_poly_coeffs γ e =
    row_vector_from_pair (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  cases e with
  | zero => exact j.elim0
  | succ k =>
    have hj : (j : ℕ) + (k - j) = k := by omega
    have h := val_mul_product p (matrix_entry_polynomial_power_degree_bound γ 0 j) (matrix_entry_polynomial_power_degree_bound γ 1 (k - j))
    rw [hj, val_row_power, val_row_power, val_expansion_charpoly_coeff_vector_truncation] at h
    simp only [Matrix.mul_apply, row_vector_from_pair, matrix_from_poly_coeffs, add_tsub_cancel_right]
    exact h

theorem charpoly_vec_mul_formula (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    matrix_from_poly_coeffs g e *ᵥ y = polynomial_logarithmic_cost_expression e (∑ j, C (y j) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, matrix_from_poly_coeffs, polynomial_logarithmic_cost_expression, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem row_mul_decomposition (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    matrix_row_to_poly (g * γ) i = C (g i 0) * matrix_row_to_poly γ 0 + C (g i 1) * matrix_row_to_poly γ 1 := by
  simp only [matrix_row_to_poly, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem mul_anti (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : matrix_from_poly_coeffs (g * γ) e = matrix_from_poly_coeffs γ e * matrix_from_poly_coeffs g e := by
  ext i j
  have h := congrFun (congrFun (matrix_map_vec_mul (g.map C) (matrix_row_to_poly γ 0, matrix_row_to_poly γ 1) e) ()) j
  rw [← matrix_fn_commutes_with_map] at h
  simp only [Matrix.mul_apply, row_vector_from_pair, Matrix.map_apply] at h
  change (matrix_row_to_poly (g * γ) 0 ^ (j : ℕ) * matrix_row_to_poly (g * γ) 1 ^ (e - 1 - j)).coeff i = _
  rw [row_mul_decomposition, row_mul_decomposition, ← h, finsetSum_coeff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul_C]
  rfl

theorem matrix_fn_identity (e : ℕ) : matrix_from_poly_coeffs (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [matrix_from_poly_coeffs, matrix_row_to_poly, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

theorem matrix_map_det_nonzero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (matrix_from_poly_coeffs g e).det ≠ 0 := by
  have h : matrix_from_poly_coeffs g e * matrix_from_poly_coeffs g⁻¹ e = 1 := by
    rw [← mul_anti, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), matrix_fn_identity]
  intro h0
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

end entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
