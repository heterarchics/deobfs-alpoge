module
public import Proofs.partial_derivative_polynomials

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k : Type} [Field k]

private theorem bivariate_swap_coefficients {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap u).coeff i).coeff j = (u.coeff j).coeff i := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← bivariate_swap_coefficients, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [bivariate_swap_coefficients, h j i hi, coeff_zero]

private theorem bivariate_swap_ne_zero {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem coeff_natDegree_le_of_mul {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds] at hX
  revert j
  rw [← bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds]
  rw [h, map_mul, natDegree_mul (bivariate_swap_ne_zero hA) (bivariate_swap_ne_zero hB)] at hX
  omega

private theorem derivative_coeff_natDegree_le {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem monic_divisor_nonunit_degree_ge_one {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem irreducible_criterion {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (quadratic_form_real_part_nonnegativity : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (existence_of_differentiable_determinant_function : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ ternary_op G (derivative G) u → u = 0) : Irreducible G := by
  have h_min_spec : G ≠ 0 := hm.ne_zero
  have h_unipotent_radical_subgroup : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, irreducible_product, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor h_unipotent_radical_subgroup h_min_spec
  have h_poly_coeff_nonneg : A ≠ 0 := irreducible_product.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact h_min_spec (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := monic_divisor_nonunit_degree_ge_one hm ⟨B, hAB⟩ irreducible_product.not_isUnit
  have total_coeff_degree : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul h_poly_coeff_nonneg hB0]
  by_cases gauss_valuation_on_polynomials : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := gauss_valuation_on_polynomials
    have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have hq_exists : Q.natDegree + 2 ≤ n := by rw [natDegree_mul h_poly_coeff_nonneg h_log_height_nonneg_2] at total_coeff_degree; omega
    have image_bound_2 := coeff_natDegree_le_of_mul (show G = Q * (A * A) by rw [hAB]; ring) h_min_spec hX
    refine h_log_height_nonneg_2 (existence_of_differentiable_determinant_function Q hq_exists image_bound_2 ⟨A ^ 2 * (unary_op Q * derivative (derivative Q) -
        derivative Q * unary_op (derivative Q)) + A * Q * (2 * unary_op A * derivative (derivative Q) -
        2 * derivative A * unary_op (derivative Q) - 2 * unary_op (derivative A) * derivative Q +
        2 * derivative (derivative A) * unary_op Q) + A * (-4 * unary_op A * derivative Q ^ 2 +
        4 * derivative A * unary_op Q * derivative Q) + Q ^ 2 * (4 * unary_op A * derivative (derivative A) -
        4 * derivative A * unary_op (derivative A)) + Q * (-2 * unary_op A * derivative A * derivative Q +
        2 * derivative A ^ 2 * unary_op Q), ?_⟩)
    rw [hAB]
    simp only [ternary_op, binary_op, derivative_mul, derivative_add, partial_derivative_mul_linear_recurrence_and_polynomial_bounds, partial_derivative_add_linear_recurrence_and_polynomial_bounds]
    ring
  ·
    have h_bounded_6 : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr irreducible_product)
    have hn2 : 1 ≤ B.natDegree := monic_divisor_nonunit_degree_ge_one hm ⟨A, by rw [hAB, mul_comm]⟩ h_bounded_6
    set n1 := A.natDegree with n1_nat_degree
    set shift_two_2 := B.natDegree with shift_two
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (shift_two_2 : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have hermitian_matrix_eq : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have h_nonvanishing_14 : (derivative B).coeff (shift_two_2 - 1) = B.leadingCoeff * (shift_two_2 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have h_val_nonneg := natDegree_derivative_le A
    have d_le_b := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_forall_k_j : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_deg_bound : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff shift_two_2 := by
          rw [show N = n1 - 1 + shift_two_2 by omega]
          exact coeff_mul_add_eq_of_natDegree_le h_val_nonneg le_rfl
        have h_s_c_ne_zero : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (shift_two_2 - 1) := by
          rw [show N = n1 + (shift_two_2 - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl d_le_b
        rw [hcu, h_s_c_ne_zero, hermitian_matrix_eq, h_nonvanishing_14]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (h_forall_k_j.trans_lt h)]
        ring
    have h_det_unit_2 : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds]
      have h_q_2 := (bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (bivariate_swap_ne_zero h_poly_coeff_nonneg) (bivariate_swap_ne_zero hB0)] at h_q_2
      have hsA := (bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds _ _).mpr
        (derivative_coeff_natDegree_le ((bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds A _).mp le_rfl))
      have hsB := (bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds _ _).mpr
        (derivative_coeff_natDegree_le ((bivariate_swap_natDegree_bound_linear_recurrence_and_polynomial_bounds B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ ternary_op G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (shift_two_2 : k[X])) * (A * derivative A * unary_op B * derivative (derivative B) -
        A * derivative A * derivative B * unary_op (derivative B) +
        A * unary_op (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * unary_op B * derivative B +
        unary_op A * derivative A * B * derivative (derivative B) -
        2 * unary_op A * derivative A * derivative B ^ 2 -
        unary_op A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * unary_op (derivative B) + 2 * derivative A ^ 2 * unary_op B * derivative B +
        derivative A * unary_op (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [ternary_op, binary_op, derivative_mul, derivative_add, derivative_sub, derivative_C,
        partial_derivative_mul_linear_recurrence_and_polynomial_bounds, partial_derivative_add_linear_recurrence_and_polynomial_bounds, partial_derivative_sub_linear_recurrence_and_polynomial_bounds, partial_derivative_const_linear_recurrence_and_polynomial_bounds, derivative_natCast, C_0]
      ring
    have h0 := existence_of_differentiable_determinant_function u0 h_deg_bound h_det_unit_2 hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (shift_two_2 : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi opaque_X_property_from_group_data => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi opaque_X_property_from_group_data)
    have hunit : IsUnit (C (shift_two_2 : k[X]) : k[X][Y]) := by
      rw [← map_natCast C shift_two_2]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar shift_two_2 (by omega) (by omega)).isUnit)
    rcases irreducible_product.prime.dvd_or_dvd hdvd with h | h
    · exact irreducible_product.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases irreducible_product.prime.dvd_or_dvd h with h | h
    · have h_deriv_ne_zero_4 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at hermitian_matrix_eq
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr h_poly_coeff_nonneg) (hcast n1 (by omega) (by omega)) hermitian_matrix_eq.symm
      have h1 := natDegree_le_of_dvd h h_deriv_ne_zero_4
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact gauss_valuation_on_polynomials h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
