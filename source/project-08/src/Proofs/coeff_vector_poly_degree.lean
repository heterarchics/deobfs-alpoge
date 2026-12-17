module

public import Proofs.step_function_matrix_poly

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
variable {A : Type} [CommRing A]

def dual_coefficient_eval (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem coeff_vector_reconstruct {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem product_degree_bound_charpoly_coeff_vector_truncation_3 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem monomial_degree_lt_charpoly_coeff_vector_truncation {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem matrix_vector_coeff_product (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    poly_shift_matrix q e e' *ᵥ dual_coefficient_eval e f = dual_coefficient_eval e' (q * f) := by
  funext r
  conv_rhs => rw [← coeff_vector_reconstruct hf]
  simp only [mulVec, dotProduct, poly_shift_matrix, dual_coefficient_eval, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem linear_form_degree_bound_charpoly_coeff_vector_truncation (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (matrix_row_to_poly g i).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_entry_power_degree_bound (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (matrix_row_to_poly g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (linear_form_degree_bound_charpoly_coeff_vector_truncation g i)

theorem mixed_power_degree_bound (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := matrix_entry_power_degree_bound g 0 j
  have h₁ := matrix_entry_power_degree_bound g 1 (e - 1 - j)
  omega

theorem coeff_vector_surjective_charpoly_coeff_vector_truncation_2 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = dual_coefficient_eval e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [dual_coefficient_eval, Fin.val_inj]

theorem coeff_vector_injective {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : dual_coefficient_eval e f = dual_coefficient_eval e f') : f = f' := by
  rw [← coeff_vector_reconstruct hf, ← coeff_vector_reconstruct hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem homogenized_eval_expanded (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem val_row_dot_product (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (matrix_row_to_poly g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [homogenized_eval_expanded, matrix_row_to_poly, coeff_X, coeff_C]
  ring

theorem val_row_pow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (matrix_row_to_poly g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [homogenized_eval_expanded]
  | succ n ih => rw [pow_succ, valuation_preserves_multiplication_valuation_ring_hom_and_derivations p (matrix_entry_power_degree_bound g i n) (linear_form_degree_bound_charpoly_coeff_vector_truncation g i), ih, val_row_dot_product, pow_succ]

theorem row_map_commute {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (matrix_row_to_poly g i).map φ = matrix_row_to_poly (g.map φ) i := by
  simp [matrix_row_to_poly]

theorem charpoly_map_commute {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrix_to_companion_matrix g e).map φ = matrix_to_companion_matrix (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, matrix_to_companion_matrix, ← row_map_commute, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem matrix_map_vec_mul (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : pair_to_monomial_matrix p e * matrix_to_companion_matrix γ e =
    pair_to_monomial_matrix (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations p (matrix_entry_power_degree_bound γ 0 j) (matrix_entry_power_degree_bound γ 1 (d - j))
  rw [val_row_pow, val_row_pow, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), homogenized_eval_expanded] at h
  exact h

theorem charpoly_vec_mul_formula (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    matrix_to_companion_matrix g e *ᵥ y = dual_coefficient_eval e (∑ j, C (y j) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, matrix_to_companion_matrix, dual_coefficient_eval, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem row_mul_decomposition (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    matrix_row_to_poly (g * γ) i = C (g i 0) * matrix_row_to_poly γ 0 + C (g i 1) * matrix_row_to_poly γ 1 := by
  simp only [matrix_row_to_poly, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem charpoly_mul_reversal (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : matrix_to_companion_matrix (g * γ) e = matrix_to_companion_matrix γ e * matrix_to_companion_matrix g e := by
  ext i j
  have h := congrFun₂ (matrix_map_vec_mul (g.map C) (matrix_row_to_poly γ 0, matrix_row_to_poly γ 1) e) () j
  simp only [← charpoly_map_commute, pair_to_monomial_matrix, Matrix.mul_apply, Matrix.map_apply, ← row_mul_decomposition] at h
  rw [matrix_to_companion_matrix, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem charpoly_one_x (e : ℕ) : matrix_to_companion_matrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [matrix_to_companion_matrix, matrix_row_to_poly, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem charpoly_det_nonzero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (matrix_to_companion_matrix g e).det ≠ 0 := by
  have h := congrArg det (charpoly_mul_reversal g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, charpoly_one_x, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
