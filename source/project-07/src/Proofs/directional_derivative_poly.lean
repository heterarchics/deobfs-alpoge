module

public import Proofs.lattice_point_conjectures

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial valuation_height_bounds_4.matrix_filtration_data

private def directional_derivative_operator (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma directional_derivative_additive_lattice_point_cardinality_bounds (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    directional_derivative_operator P v (p + q) = directional_derivative_operator P v p + directional_derivative_operator P v q := by
  simp [directional_derivative_operator, mul_add, Finset.sum_add_distrib]

private lemma directional_derivative_subtractive_lattice_point_cardinality_bounds (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    directional_derivative_operator P v (p - q) = directional_derivative_operator P v p - directional_derivative_operator P v q := by
  simp [directional_derivative_operator, mul_sub, Finset.sum_sub_distrib]

private lemma directional_derivative_of_one (P v) : directional_derivative_operator P v 1 = 0 := by
  simp [directional_derivative_operator]

private lemma directional_derivative_of_square (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    directional_derivative_operator P v (p ^ 2) = 2 * aeval P p * directional_derivative_operator P v p := by
  simp only [directional_derivative_operator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma directional_derivative_of_inl_variable (P v) (j : Fin 4) : directional_derivative_operator P v (X (.inl j)) = 0 := by
  simp [directional_derivative_operator]

private lemma directional_derivative_of_inr_variable (P v) (l₀ : Fin 2 ⊕ Fin 10) : directional_derivative_operator P v (X (.inr l₀)) = v l₀ := by
  rw [directional_derivative_operator, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma aeval_pderiv_inr_eq_eval_derivative (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = directional_derivative_operator P (Pi.single l₀ 1) p := by
  rw [directional_derivative_operator, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def fin9_to_fin3_cyclic : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma derivative_at_zero_index (c : Fin 3) (P v) :
    directional_derivative_operator P v (polynomial_system c 0) = 2 * ∑ i, P (.inr (variable_type_map c i)) * v (variable_type_map c i) := by
  simp [polynomial_system, directional_derivative_additive_lattice_point_cardinality_bounds, directional_derivative_subtractive_lattice_point_cardinality_bounds, directional_derivative_of_square, directional_derivative_of_inl_variable, directional_derivative_of_inr_variable, Fin.sum_univ_three]
  ring

private lemma derivative_at_succ_index (c : Fin 3) (P v) (k : Fin 9) :
    directional_derivative_operator P v (polynomial_system c k.succ) = v (.inr k.succ) - v (variable_type_map c (fin9_to_fin3_cyclic k)) := by
  fin_cases k <;>
    simp [polynomial_system, fin9_to_fin3_cyclic, directional_derivative_additive_lattice_point_cardinality_bounds, directional_derivative_subtractive_lattice_point_cardinality_bounds, directional_derivative_of_one, directional_derivative_of_inl_variable, directional_derivative_of_inr_variable]

private lemma ne_inr_succ (c i : Fin 3) (k : Fin 9) : variable_type_map c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [variable_type_map, eq_comm, Fin.succ_ne_zero]

private lemma submatrix_det_eq_one (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (polynomial_system c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, aeval_pderiv_inr_eq_eval_derivative, derivative_at_succ_index,
    Matrix.one_apply]
  simp [Pi.single_apply, ne_inr_succ]

private lemma pderiv_succ_of_zero_index_is_zero (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (polynomial_system c 0)) = 0 := by
  simp [aeval_pderiv_inr_eq_eval_derivative, derivative_at_zero_index, ne_inr_succ]

private lemma diag_eq_inr_zero (c : Fin 3) : variable_type_map c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma offdiag_ne_inr_zero {c i : Fin 3} (h : i ≠ c) : variable_type_map c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [variable_type_map]

private lemma pderiv_inr_zero_of_base_poly (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (polynomial_system c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [aeval_pderiv_inr_eq_eval_derivative, derivative_at_zero_index, Finset.sum_eq_single c]
  · rw [diag_eq_inr_zero, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [offdiag_ne_inr_zero hi]
  · simp

private lemma at_eq_x (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : evaluation_vector_lattice_point_cardinality_bounds c x x₀ (variable_type_map c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def inverse_matrix_entry (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = pair_index_map_lattice_point_cardinality_bounds c a then 1 else if j = c then -(x (pair_index_map_lattice_point_cardinality_bounds c a) : ℚ) / x c else 0

private def inverse_matrix_row (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => inverse_matrix_entry c x a (pair_index_map_lattice_point_cardinality_bounds c t))
    (Fin.cons (inverse_matrix_entry c x a c) fun k => inverse_matrix_entry c x a (fin9_to_fin3_cyclic k))

private lemma inverse_row_at (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    inverse_matrix_row c x a (variable_type_map c i) = inverse_matrix_entry c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem existence_conjecture_main_theorem : existence_conjecture := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨inverse_matrix_row c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [squared_norm, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [polynomial_system, parameter_vector, evaluation_vector_lattice_point_cardinality_bounds, variable_type_map, pair_index_map_lattice_point_cardinality_bounds] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, submatrix_det_eq_one]
      simp only [Matrix.of_apply, pderiv_inr_zero_of_base_poly, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, pderiv_succ_of_zero_index_is_zero, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [inverse_matrix_row, inverse_matrix_entry, pair_index_map_lattice_point_cardinality_bounds]
  · intro s i
    show directional_derivative_operator _ (inverse_matrix_row c x s) (polynomial_system c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [derivative_at_zero_index]
      simp only [Sum.elim_inr, at_eq_x, inverse_row_at]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [inverse_matrix_entry, pair_index_map_lattice_point_cardinality_bounds, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [derivative_at_succ_index, inverse_row_at]
      simp [inverse_matrix_row]

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
