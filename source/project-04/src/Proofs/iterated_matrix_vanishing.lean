import Mathlib
import Proofs.matrix_derivation_solution
import Proofs.derivation_explicit_vectors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.valuation_approximation_3

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M elliptic_torsion_conjecture.M.explicit_xi_derivations

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M elliptic_torsion_conjecture.M.explicit_xi_derivations

theorem V_cubic_form_vanishes (p r c : Fin 3) : V ℚ p (sl3_matrix_instance ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X]
  have h2 : V ℚ p (2 : mv_poly_fin5 ℚ) = 0 := degree_bound_by_discriminant ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [sl3_matrix_instance, sl3_matrix_from_parameters, discriminant_coeff, x1_2, x0_2, Derivation.leibniz, hl, ha, h2]

theorem V_iterated_vanishes (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (iterated_matrix_recurrence j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases unitary_inverse_product : m = c
    · subst unitary_inverse_product; simp [iterated_matrix_recurrence]
    · simp [iterated_matrix_recurrence, unitary_inverse_product]
  | succ j ih =>
    intro p m c
    simp only [iterated_matrix_recurrence, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, derivation_of_V_operator, ih, V_cubic_form_vanishes, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem factorial_derivative_scaling (b : mv_poly_fin5 ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : mv_poly_fin5 ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : mv_poly_fin5 ℚ) + 1) = algebraMap ℚ (mv_poly_fin5 ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M

section G
variable {sum_lo_sq_times K : Type} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

theorem derivation_matrix_product_rule_valuation_approximation_4 (generator_difference : Derivation sum_lo_sq_times K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map generator_difference = A.map generator_difference * B + A * B.map generator_difference := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem derivation_vector_matrix_identity (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) (cost_structure : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (three_row_matrix_from_sequence generator_difference l n * cost_structure) i 2 = modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l n)) i)
    (h0 : ∀ r, cost_structure r 0 = ![0, 1, 0] r) (h1 : ∀ r, cost_structure r 1 = ![0, 0, 1] r) :
    (three_row_matrix_from_sequence generator_difference l n).map generator_difference - generator_difference l • (matrix_from_element_and_half l * three_row_matrix_from_sequence generator_difference l n) = three_row_matrix_from_sequence generator_difference l n * cost_structure := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]
  · show _ = (three_row_matrix_from_sequence generator_difference l n * cost_structure) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]

end G


end elliptic_torsion_conjecture.M.valuation_approximation_3

namespace elliptic_torsion_conjecture.M

open MvPolynomial elliptic_torsion_conjecture.M.valuation_approximation_3

theorem main_result_33 : iterated_matrix_recurrence_vanishing := by
  intro k j
  ext m c
  simp [elliptic_torsion_conjecture.M.valuation_approximation_3.V_iterated_vanishes]

theorem corollary : derivation_compatibility_matrix_derivation_solution := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [apply_derivation_to_power_series, taylor_series_of_element, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [factorial_derivative_scaling b j, mul_comm]
  · simp only [taylor_series_of_element, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [factorial_derivative_scaling b j, mul_comm]

theorem final_result : matrix_wronskian_derivative_identity := by
  intro sum_lo_sq_times K _ _ _ generator_difference l l' n n' det_bound_divisibility hyp
  set dimension_parameters := three_row_matrix_from_sequence generator_difference l n with mem_adjoin_inverse_eval
  set three_row_matrix := three_row_matrix_from_sequence generator_difference l' n' with h_three_row_matrix_def
  set v := modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l n))
  have hU : IsUnit dimension_parameters.det := isUnit_iff_ne_zero.mpr det_bound_divisibility
  let cost_structure : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (dimension_parameters⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, cost_structure r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, cost_structure r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * cost_structure) i 2 = (A.mulVec (dimension_parameters⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, cost_structure]
  have hT : dimension_parameters.map generator_difference - generator_difference l • (matrix_from_element_and_half l * dimension_parameters) = dimension_parameters * cost_structure := by
    apply derivation_vector_matrix_identity generator_difference l n cost_structure _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : three_row_matrix.map generator_difference - generator_difference l' • (matrix_from_element_and_half l' * three_row_matrix) = three_row_matrix * cost_structure := by
    apply derivation_vector_matrix_identity generator_difference l' n' cost_structure _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := three_row_matrix * dimension_parameters⁻¹
  have hPN : Ps * dimension_parameters = three_row_matrix := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map generator_difference * dimension_parameters = (generator_difference l' • (matrix_from_element_and_half l' * Ps) - generator_difference l • (Ps * matrix_from_element_and_half l)) * dimension_parameters := by
    have e1 := derivation_matrix_product_rule_valuation_approximation_4 generator_difference Ps dimension_parameters
    rw [hPN] at e1
    have e2 : three_row_matrix.map generator_difference = generator_difference l' • (matrix_from_element_and_half l' * three_row_matrix) + three_row_matrix * cost_structure := by rw [← hT']; abel
    have eval_rename_sum_inr_eq_aeval_map : dimension_parameters.map generator_difference = generator_difference l • (matrix_from_element_and_half l * dimension_parameters) + dimension_parameters * cost_structure := by rw [← hT]; abel
    rw [eval_rename_sum_inr_eq_aeval_map, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps dimension_parameters cost_structure, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (matrix_from_element_and_half l') Ps dimension_parameters, hPN,
      Matrix.mul_assoc Ps (matrix_from_element_and_half l) dimension_parameters]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * dimension_parameters⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end elliptic_torsion_conjecture.M
