import Mathlib
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.polynomial_coefficient_identities

open Matrix

noncomputable section

def nonvanishing_derivation_expression : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]
    (s : K) (exponent_phase : Derivation sum_lo_sq_times K K) (l : K), torsion_valuation_setup s exponent_phase l →
    ∀ r : K, 2 * l * (l - 1) * exponent_phase r + exponent_phase l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {sum_lo_sq_times K : Type*} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

def single_element (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def scalar_triple_product (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem derivation_two_is_zero_polynomial_coefficient_identities (exponent_phase : Derivation sum_lo_sq_times K K) : exponent_phase (2 : K) = 0 := by
  simpa using exponent_phase.map_natCast 2

theorem modified_derivative_component_formulas (exponent_phase : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) :
    modified_derivative_sequence exponent_phase l n 0 = exponent_phase (n 0) - exponent_phase l * (2 * elliptic_torsion_conjecture.a l * n 1) ∧
    modified_derivative_sequence exponent_phase l n 1 = exponent_phase (n 1) - exponent_phase l * (-(1 / 2) * n 0 + elliptic_torsion_conjecture.a l * n 2) ∧
    modified_derivative_sequence exponent_phase l n 2 = exponent_phase (n 2) - exponent_phase l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [modified_derivative_sequence, matrix_from_element_and_half, sl3_matrix_from_parameters, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem modified_derivative_cross_product_levibivita (exponent_phase : Derivation sum_lo_sq_times K K) (l : K) (n m : Fin 3 → K) :
    modified_derivative_sequence exponent_phase l (single_element n m) = single_element (modified_derivative_sequence exponent_phase l n) m + single_element n (modified_derivative_sequence exponent_phase l m) := by
  obtain ⟨a0, a1, a2⟩ := modified_derivative_component_formulas exponent_phase l (single_element n m)
  obtain ⟨n0, n1, real_combined_power_bound⟩ := modified_derivative_component_formulas exponent_phase l n
  obtain ⟨m0, m1, rho_inv_mul_eq_one⟩ := modified_derivative_component_formulas exponent_phase l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [single_element, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [single_element, Pi.add_apply, n0, n1, real_combined_power_bound, m0, m1, rho_inv_mul_eq_one]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [single_element, Pi.add_apply, n1, real_combined_power_bound, m1, rho_inv_mul_eq_one]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring

theorem cross_self_zero (n : Fin 3 → K) : single_element n n = 0 := by
  funext i; fin_cases i <;> simp [single_element, mul_comm]

theorem double_cross_product_identity (n m p : Fin 3 → K) : single_element (single_element n m) (single_element n p) = (-4 * scalar_triple_product n m p) • n := by
  funext i; fin_cases i <;> simp [single_element, scalar_triple_product] <;> ring

theorem cross_product_zero_implies_parallel_polynomial_coefficient_identities [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : single_element n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [single_element] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem determinant_of_modified_derivative_matrix (exponent_phase : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) :
    (three_row_matrix_from_sequence exponent_phase l n).det = scalar_triple_product n (modified_derivative_sequence exponent_phase l n) (modified_derivative_sequence exponent_phase l (modified_derivative_sequence exponent_phase l n)) := by
  simp [three_row_matrix_from_sequence, Matrix.det_fin_three, scalar_triple_product]; ring

theorem existence_of_eigenvector_under_vanishing_wronskian [CharZero K] (exponent_phase : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : scalar_triple_product n (modified_derivative_sequence exponent_phase l n) (modified_derivative_sequence exponent_phase l (modified_derivative_sequence exponent_phase l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, modified_derivative_sequence exponent_phase l v = β • v := by
  by_cases hc : single_element n (modified_derivative_sequence exponent_phase l n) = 0
  · obtain ⟨β, hβ⟩ := cross_product_zero_implies_parallel_polynomial_coefficient_identities hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply cross_product_zero_implies_parallel_polynomial_coefficient_identities hc
    rw [modified_derivative_cross_product_levibivita, cross_self_zero, zero_add, double_cross_product_identity, hd]; simp

end Field

section Main

variable {sum_lo_sq_times K : Type*} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K] [CharZero K]

theorem derivation_triple_product_rule (exponent_phase : Derivation sum_lo_sq_times K K) (x y z : K) :
    exponent_phase (x * y * z) = exponent_phase x * y * z + x * exponent_phase y * z + x * y * exponent_phase z := by
  simp [Derivation.leibniz]; ring

theorem derivation_inverse_two_is_zero (exponent_phase : Derivation sum_lo_sq_times K K) : exponent_phase ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, derivation_two_is_zero_polynomial_coefficient_identities]; simp

theorem eigenvector_component_formulas (exponent_phase : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K)
    (ratio_le_sum_cross : modified_derivative_sequence exponent_phase l v = β • v) :
    exponent_phase (v 0) = β * v 0 + exponent_phase l * (2 * elliptic_torsion_conjecture.a l * v 1) ∧
    exponent_phase (v 1) = β * v 1 + exponent_phase l * (-(2⁻¹) * v 0 + elliptic_torsion_conjecture.a l * v 2) ∧
    exponent_phase (v 2) = β * v 2 - exponent_phase l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := modified_derivative_component_formulas exponent_phase l v
  have h0 := congrFun ratio_le_sum_cross 0
  have h1 := congrFun ratio_le_sum_cross 1
  have h2 := congrFun ratio_le_sum_cross 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem a_values_nonzero {l : K} (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) : elliptic_torsion_conjecture.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr l_ne_one
  simp [elliptic_torsion_conjecture.a, h_last_bound_2, this]

theorem coefficient_a_inverse_identity {l : K} (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) : 2 * l * (l - 1) * elliptic_torsion_conjecture.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr l_ne_one
  simp only [elliptic_torsion_conjecture.a]; field_simp

theorem eigenvector_first_component_nonzero (exponent_phase : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K) (hdl : exponent_phase l ≠ 0)
    (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (cons_le_sum_pairs : v ≠ 0) (ratio_le_sum_cross : modified_derivative_sequence exponent_phase l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := eigenvector_component_formulas exponent_phase l β v ratio_le_sum_cross
  have ha := a_values_nonzero h_last_bound_2 l_ne_one
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply cons_le_sum_pairs; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem derivation_of_hessian_determinant (exponent_phase : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K) (ratio_le_sum_cross : modified_derivative_sequence exponent_phase l v = β • v) :
    exponent_phase (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := eigenvector_component_formulas exponent_phase l β v ratio_le_sum_cross
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem nonvanishing_hessian_contradiction (hM2 : int_2x2_matrix) (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K]
    [Algebra sum_lo_sq_times K] (s : K) (exponent_phase : Derivation sum_lo_sq_times K K) (l : K) (hS : torsion_valuation_setup s exponent_phase l) (β : K)
    (v : Fin 3 → K) (cons_le_sum_pairs : v ≠ 0) (ratio_le_sum_cross : modified_derivative_sequence exponent_phase l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap sum_lo_sq_times K).injective
  obtain ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ := hS
  have he := eigenvector_first_component_nonzero exponent_phase l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs ratio_le_sum_cross
  obtain ⟨h0, h1, h2⟩ := eigenvector_component_formulas exponent_phase l β v ratio_le_sum_cross
  set adjusted_quadratic_form := (v 1 * v 1 - v 0 * v 2)⁻¹ with h_inv_ge_one
  have gen_diff_eq : exponent_phase adjusted_quadratic_form = -2 * β * adjusted_quadratic_form := by
    rw [h_inv_ge_one, Derivation.leibniz_inv, derivation_of_hessian_determinant exponent_phase l β v ratio_le_sum_cross, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * adjusted_quadratic_form
  have hΨ : Ψ.map exponent_phase = exponent_phase l • (matrix_from_element_and_half l * Ψ) - exponent_phase l • (Ψ * matrix_from_element_and_half l) := by
    have h_psi_factorization : ∀ i j, Ψ i j = v i * w j * adjusted_quadratic_form := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have exists_lift_with_decomposition : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, h_psi_factorization]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, h_psi_factorization,
      smul_eq_mul, derivation_triple_product_rule]
    fin_cases i <;> fin_cases j <;>
      simp [matrix_from_element_and_half, sl3_matrix_from_parameters, hw0, hw1, exists_lift_with_decomposition, Derivation.leibniz, derivation_inverse_two_is_zero, h0, h1, h2, gen_diff_eq] <;> ring
  have := hM2 sum_lo_sq_times K s exponent_phase l l ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ h_last_bound_2 l_ne_one Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * adjusted_quadratic_form := rfl
  rw [e] at this
  have h_inv_ne_zero : adjusted_quadratic_form ≠ 0 := inv_ne_zero hq
  simp [he, h_inv_ne_zero] at this

theorem degenerate_hessian_ratio_identity (exponent_phase : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K)
    (hdl : exponent_phase l ≠ 0) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (cons_le_sum_pairs : v ≠ 0) (ratio_le_sum_cross : modified_derivative_sequence exponent_phase l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * exponent_phase (v 1 / v 0) + exponent_phase l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := eigenvector_first_component_nonzero exponent_phase l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs ratio_le_sum_cross
  obtain ⟨h0, h1, _⟩ := eigenvector_component_formulas exponent_phase l β v ratio_le_sum_cross
  have imaginary_part_inequality := coefficient_a_inverse_identity (K := K) h_last_bound_2 l_ne_one
  set r := v 1 / v 0 with hr0
  have norm_inv_two_real_le_one : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : exponent_phase r * v 0 ^ 2 = v 0 * exponent_phase (v 1) - v 1 * exponent_phase (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * exponent_phase r + exponent_phase l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + exponent_phase l * (r * v 0 + v 1) * norm_inv_two_real_le_one
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - exponent_phase l * hq
      + exponent_phase l * (v 0 * v 2 - 2 * v 1 ^ 2) * imaginary_part_inequality
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem injective_fderiv_existence_main (hM2 : int_2x2_matrix) (hR : nonvanishing_derivation_expression) : limit_height_properties := by
  intro sum_lo_sq_times K _ _ _ _ s exponent_phase l hS n hn det_bound_divisibility
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap sum_lo_sq_times K).injective
  rw [determinant_of_modified_derivative_matrix] at det_bound_divisibility
  obtain ⟨v, cons_le_sum_pairs, β, ratio_le_sum_cross⟩ := existence_of_eigenvector_under_vanishing_wronskian exponent_phase l n hn det_bound_divisibility
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ := hS
    exact hR sum_lo_sq_times K s exponent_phase l ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ (v 1 / v 0)
      (degenerate_hessian_ratio_identity exponent_phase l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs ratio_le_sum_cross hq)
  · exact nonvanishing_hessian_contradiction hM2 sum_lo_sq_times K s exponent_phase l hS β v cons_le_sum_pairs ratio_le_sum_cross hq

end Main

end

end elliptic_torsion_conjecture.M.polynomial_coefficient_identities
