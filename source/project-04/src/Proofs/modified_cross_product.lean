import Mathlib
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.polynomial_coefficient_identities

open Matrix

noncomputable section

def nonvanishing_derivation_expression : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]
    (s : K) (generator_difference : Derivation sum_lo_sq_times K K) (l : K), torsion_valuation_setup s generator_difference l →
    ∀ r : K, 2 * l * (l - 1) * generator_difference r + generator_difference l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {sum_lo_sq_times K : Type*} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

def single_element (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def scalar_triple_product (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem derivation_two_is_zero_polynomial_coefficient_identities (generator_difference : Derivation sum_lo_sq_times K K) : generator_difference (2 : K) = 0 := by
  simpa using generator_difference.map_natCast 2

theorem modified_derivative_component_formulas (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) :
    modified_derivative_sequence generator_difference l n 0 = generator_difference (n 0) - generator_difference l * (2 * elliptic_torsion_conjecture.a l * n 1) ∧
    modified_derivative_sequence generator_difference l n 1 = generator_difference (n 1) - generator_difference l * (-(1 / 2) * n 0 + elliptic_torsion_conjecture.a l * n 2) ∧
    modified_derivative_sequence generator_difference l n 2 = generator_difference (n 2) - generator_difference l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [modified_derivative_sequence, matrix_from_element_and_half, sl3_matrix_from_parameters, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem modified_derivative_cross_product_levibivita (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n m : Fin 3 → K) :
    modified_derivative_sequence generator_difference l (single_element n m) = single_element (modified_derivative_sequence generator_difference l n) m + single_element n (modified_derivative_sequence generator_difference l m) := by
  obtain ⟨a0, a1, a2⟩ := modified_derivative_component_formulas generator_difference l (single_element n m)
  obtain ⟨n0, n1, shift_two⟩ := modified_derivative_component_formulas generator_difference l n
  obtain ⟨m0, m1, double_poly_map⟩ := modified_derivative_component_formulas generator_difference l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [single_element, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [single_element, Pi.add_apply, n0, n1, shift_two, m0, m1, double_poly_map]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [single_element, Pi.add_apply, n1, shift_two, m1, double_poly_map]
    simp [Derivation.leibniz, derivation_two_is_zero_polynomial_coefficient_identities]; ring

theorem cross_product_self_is_zero (n : Fin 3 → K) : single_element n n = 0 := by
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

theorem determinant_of_modified_derivative_matrix (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) :
    (three_row_matrix_from_sequence generator_difference l n).det = scalar_triple_product n (modified_derivative_sequence generator_difference l n) (modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l n)) := by
  simp [three_row_matrix_from_sequence, Matrix.det_fin_three, scalar_triple_product]; ring

theorem existence_of_eigenvector_under_vanishing_wronskian [CharZero K] (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : scalar_triple_product n (modified_derivative_sequence generator_difference l n) (modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, modified_derivative_sequence generator_difference l v = β • v := by
  by_cases hc : single_element n (modified_derivative_sequence generator_difference l n) = 0
  · obtain ⟨β, hβ⟩ := cross_product_zero_implies_parallel_polynomial_coefficient_identities hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply cross_product_zero_implies_parallel_polynomial_coefficient_identities hc
    rw [modified_derivative_cross_product_levibivita, cross_product_self_is_zero, zero_add, double_cross_product_identity, hd]; simp

end Field

section Main

variable {sum_lo_sq_times K : Type*} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K] [CharZero K]

theorem derivation_triple_product_rule (generator_difference : Derivation sum_lo_sq_times K K) (x y z : K) :
    generator_difference (x * y * z) = generator_difference x * y * z + x * generator_difference y * z + x * y * generator_difference z := by
  simp [Derivation.leibniz]; ring

theorem derivation_inverse_two_is_zero (generator_difference : Derivation sum_lo_sq_times K K) : generator_difference ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, derivation_two_is_zero_polynomial_coefficient_identities]; simp

theorem eigenvector_component_formulas (generator_difference : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K)
    (fatou_component : modified_derivative_sequence generator_difference l v = β • v) :
    generator_difference (v 0) = β * v 0 + generator_difference l * (2 * elliptic_torsion_conjecture.a l * v 1) ∧
    generator_difference (v 1) = β * v 1 + generator_difference l * (-(2⁻¹) * v 0 + elliptic_torsion_conjecture.a l * v 2) ∧
    generator_difference (v 2) = β * v 2 - generator_difference l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := modified_derivative_component_formulas generator_difference l v
  have h0 := congrFun fatou_component 0
  have h1 := congrFun fatou_component 1
  have h2 := congrFun fatou_component 2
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

theorem eigenvector_first_component_nonzero (generator_difference : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K) (hdl : generator_difference l ≠ 0)
    (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (cons_le_sum_pairs : v ≠ 0) (fatou_component : modified_derivative_sequence generator_difference l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := eigenvector_component_formulas generator_difference l β v fatou_component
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

theorem derivation_of_hessian_determinant (generator_difference : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K) (fatou_component : modified_derivative_sequence generator_difference l v = β • v) :
    generator_difference (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := eigenvector_component_formulas generator_difference l β v fatou_component
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem nonvanishing_hessian_contradiction (hM2 : log_height_iteration_bound) (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K]
    [Algebra sum_lo_sq_times K] (s : K) (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (hS : torsion_valuation_setup s generator_difference l) (β : K)
    (v : Fin 3 → K) (cons_le_sum_pairs : v ≠ 0) (fatou_component : modified_derivative_sequence generator_difference l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap sum_lo_sq_times K).injective
  obtain ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ := hS
  have he := eigenvector_first_component_nonzero generator_difference l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs fatou_component
  obtain ⟨h0, h1, h2⟩ := eigenvector_component_formulas generator_difference l β v fatou_component
  set adjusted_quadratic_form := (v 1 * v 1 - v 0 * v 2)⁻¹ with h_inv_ge_one
  have gen_diff_eq : generator_difference adjusted_quadratic_form = -2 * β * adjusted_quadratic_form := by
    rw [h_inv_ge_one, Derivation.leibniz_inv, derivation_of_hessian_determinant generator_difference l β v fatou_component, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * adjusted_quadratic_form
  have hΨ : Ψ.map generator_difference = generator_difference l • (matrix_from_element_and_half l * Ψ) - generator_difference l • (Ψ * matrix_from_element_and_half l) := by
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
  have := hM2 sum_lo_sq_times K s generator_difference l l ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ h_last_bound_2 l_ne_one Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * adjusted_quadratic_form := rfl
  rw [e] at this
  have h_inv_ne_zero : adjusted_quadratic_form ≠ 0 := inv_ne_zero hq
  simp [he, h_inv_ne_zero] at this

theorem degenerate_hessian_ratio_identity (generator_difference : Derivation sum_lo_sq_times K K) (l β : K) (v : Fin 3 → K)
    (hdl : generator_difference l ≠ 0) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (cons_le_sum_pairs : v ≠ 0) (fatou_component : modified_derivative_sequence generator_difference l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * generator_difference (v 1 / v 0) + generator_difference l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := eigenvector_first_component_nonzero generator_difference l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs fatou_component
  obtain ⟨h0, h1, _⟩ := eigenvector_component_formulas generator_difference l β v fatou_component
  have imaginary_part_inequality := coefficient_a_inverse_identity (K := K) h_last_bound_2 l_ne_one
  set r := v 1 / v 0 with hr0
  have norm_inv_two_real_le_one : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : generator_difference r * v 0 ^ 2 = v 0 * generator_difference (v 1) - v 1 * generator_difference (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * generator_difference r + generator_difference l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + generator_difference l * (r * v 0 + v 1) * norm_inv_two_real_le_one
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - generator_difference l * hq
      + generator_difference l * (v 0 * v 2 - 2 * v 1 ^ 2) * imaginary_part_inequality
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem injective_fderiv_existence_main (hM2 : log_height_iteration_bound) (hR : nonvanishing_derivation_expression) : limit_height_properties := by
  intro sum_lo_sq_times K _ _ _ _ s generator_difference l hS n hn det_bound_divisibility
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap sum_lo_sq_times K).injective
  rw [determinant_of_modified_derivative_matrix] at det_bound_divisibility
  obtain ⟨v, cons_le_sum_pairs, β, fatou_component⟩ := existence_of_eigenvector_under_vanishing_wronskian generator_difference l n hn det_bound_divisibility
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ := hS
    exact hR sum_lo_sq_times K s generator_difference l ⟨pred_trace, hfin, hdl, h_last_bound_2, l_ne_one⟩ (v 1 / v 0)
      (degenerate_hessian_ratio_identity generator_difference l β v hdl h_last_bound_2 l_ne_one cons_le_sum_pairs fatou_component hq)
  · exact nonvanishing_hessian_contradiction hM2 sum_lo_sq_times K s generator_difference l hS β v cons_le_sum_pairs fatou_component hq

end Main

end

end elliptic_torsion_conjecture.M.polynomial_coefficient_identities
