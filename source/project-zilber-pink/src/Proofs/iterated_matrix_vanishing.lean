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
  have h2 : V ℚ p (2 : mv_poly_fin5 ℚ) = 0 := two_pow_d_le_D ℚ _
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
variable {entropy_bound_function K : Type} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K]

theorem derivation_matrix_product_rule_valuation_approximation_4 (indicator_vec : Derivation entropy_bound_function K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map indicator_vec = A.map indicator_vec * B + A * B.map indicator_vec := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem derivation_vector_matrix_identity (indicator_vec : Derivation entropy_bound_function K K) (l : K) (n : Fin 3 → K) (theta_function_properties_trace_identities_and_valuation_bounds : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (three_row_matrix_from_sequence indicator_vec l n * theta_function_properties_trace_identities_and_valuation_bounds) i 2 = modified_derivative_sequence indicator_vec l (modified_derivative_sequence indicator_vec l (modified_derivative_sequence indicator_vec l n)) i)
    (h0 : ∀ r, theta_function_properties_trace_identities_and_valuation_bounds r 0 = ![0, 1, 0] r) (h1 : ∀ r, theta_function_properties_trace_identities_and_valuation_bounds r 1 = ![0, 0, 1] r) :
    (three_row_matrix_from_sequence indicator_vec l n).map indicator_vec - indicator_vec l • (matrix_from_element_and_half l * three_row_matrix_from_sequence indicator_vec l n) = three_row_matrix_from_sequence indicator_vec l n * theta_function_properties_trace_identities_and_valuation_bounds := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]
  · show _ = (three_row_matrix_from_sequence indicator_vec l n * theta_function_properties_trace_identities_and_valuation_bounds) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, three_row_matrix_from_sequence, modified_derivative_sequence, Matrix.mulVec, dotProduct]

end G


end elliptic_torsion_conjecture.M.valuation_approximation_3

namespace elliptic_torsion_conjecture.M

open MvPolynomial elliptic_torsion_conjecture.M.valuation_approximation_3

theorem main_result_40 : iterated_matrix_recurrence_vanishing := by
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
  intro entropy_bound_function K _ _ _ indicator_vec l l' n n' differentiability_of_matrix_determinant hyp
  set seminorm_structure := three_row_matrix_from_sequence indicator_vec l n with mem_adjoin_inverse_eval
  set three_row_matrix := three_row_matrix_from_sequence indicator_vec l' n' with h_three_row_matrix_def
  set v := modified_derivative_sequence indicator_vec l (modified_derivative_sequence indicator_vec l (modified_derivative_sequence indicator_vec l n))
  have hU : IsUnit seminorm_structure.det := isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant
  let theta_function_properties_trace_identities_and_valuation_bounds : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (seminorm_structure⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, theta_function_properties_trace_identities_and_valuation_bounds r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, theta_function_properties_trace_identities_and_valuation_bounds r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * theta_function_properties_trace_identities_and_valuation_bounds) i 2 = (A.mulVec (seminorm_structure⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, theta_function_properties_trace_identities_and_valuation_bounds]
  have hT : seminorm_structure.map indicator_vec - indicator_vec l • (matrix_from_element_and_half l * seminorm_structure) = seminorm_structure * theta_function_properties_trace_identities_and_valuation_bounds := by
    apply derivation_vector_matrix_identity indicator_vec l n theta_function_properties_trace_identities_and_valuation_bounds _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : three_row_matrix.map indicator_vec - indicator_vec l' • (matrix_from_element_and_half l' * three_row_matrix) = three_row_matrix * theta_function_properties_trace_identities_and_valuation_bounds := by
    apply derivation_vector_matrix_identity indicator_vec l' n' theta_function_properties_trace_identities_and_valuation_bounds _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := three_row_matrix * seminorm_structure⁻¹
  have hPN : Ps * seminorm_structure = three_row_matrix := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map indicator_vec * seminorm_structure = (indicator_vec l' • (matrix_from_element_and_half l' * Ps) - indicator_vec l • (Ps * matrix_from_element_and_half l)) * seminorm_structure := by
    have e1 := derivation_matrix_product_rule_valuation_approximation_4 indicator_vec Ps seminorm_structure
    rw [hPN] at e1
    have e2 : three_row_matrix.map indicator_vec = indicator_vec l' • (matrix_from_element_and_half l' * three_row_matrix) + three_row_matrix * theta_function_properties_trace_identities_and_valuation_bounds := by rw [← hT']; abel
    have g_inverse_lipschitz : seminorm_structure.map indicator_vec = indicator_vec l • (matrix_from_element_and_half l * seminorm_structure) + seminorm_structure * theta_function_properties_trace_identities_and_valuation_bounds := by rw [← hT]; abel
    rw [g_inverse_lipschitz, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps seminorm_structure theta_function_properties_trace_identities_and_valuation_bounds, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (matrix_from_element_and_half l') Ps seminorm_structure, hPN,
      Matrix.mul_assoc Ps (matrix_from_element_and_half l) seminorm_structure]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * seminorm_structure⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end elliptic_torsion_conjecture.M
