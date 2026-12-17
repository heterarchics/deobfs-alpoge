module
public import Proofs.polynomial_map_commutes
public import Proofs.coeff_total_degree_bounds
public import Proofs.divisibility_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.One
namespace hasse_naturality_bound
open Polynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.polynomial_l1_norm_height height_bounds

theorem coeff_of_X_composition_divisibility (D d : ℕ) (i : ℕ) :
    divisibility_with_height_def D 0 (3 * d + 2) ((monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (3 * d + 2) Q := by
    refine poly_degree_monotone_algebraic_independence_bounding (g := 2 * d + 1) (by omega) (degree_add_height_degree_bounds_2 (g := 2 * d)
      (poly_degree_monotone_algebraic_independence_bounding (g := d * 1) (by omega) ?_)
      (poly_degree_monotone_algebraic_independence_bounding (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (order_bound_sum _ _ fun j _ => ?_)))
    · exact pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift (σ := Option (Fin d)) none) d
    · exact poly_degree_monotone_algebraic_independence_bounding (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift _) _))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (implies_optionEquivLeft hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, coeff_map]

theorem coeff_of_neg_X_composition_divisibility (D d : ℕ) (i : ℕ) :
    divisibility_with_height_def D 0 (3 * d + 2) (((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact degree_add_height_degree_bounds_2 (height_C_polynomial_l1_norm_height (by norm_num)) (degree_neg_height_degree_bounds_2 (coeff_bound_variable_coefficient_bound_shift _))
  have hQ : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (3 * d + 2) Q := by
    refine poly_degree_monotone_algebraic_independence_bounding (g := 0 + (3 * d + 2)) (by omega) (coeff_bound_mul_coefficient_bound_shift (g := 0) (height_C_polynomial_l1_norm_height (by simp)) ?_)
    refine degree_add_height_degree_bounds_2 (g := 3 * d + 1) (poly_degree_monotone_algebraic_independence_bounding (g := d * 2) (by omega) ?_)
      (poly_degree_monotone_algebraic_independence_bounding (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (order_bound_sum _ _ fun j _ => ?_))
    · exact pow_ball_containment_algebraic_dependence h1 d
    · exact poly_degree_monotone_algebraic_independence_bounding (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (pow_ball_containment_algebraic_dependence h1 _))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (implies_optionEquivLeft hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, coeff_map]

theorem existence_bounded_integer_poly {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions b F) :
    bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.choice_admissibility 2 b F := h

theorem thirteen_pow_le_factorial_sq_divisibility_height_bounds_2 (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_expression_upper_bound_by_degree_factorial_bound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤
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
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq_divisibility_height_bounds_2 d) (Nat.pow_le_pow_left h1 2)) (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end hasse_naturality_bound

open hasse_naturality_bound height_bounds bounded_height_framework_2.V.primcodable_structure.polynomial_l1_norm_height in
theorem main_height_bound_with_integrality : hasse_naturality_bound := by
  refine ⟨fun R S _ _ _ _ φ d t => commutes_with_map.commutes_with_tuple_map_op_b φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨commutes_with_map.length_bound_of_op_b _, fun f hf =>
    ⟨total_degree_bounds.of_X_totalDegree_bound d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      divisibility_with_height_def d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, reversed_hasse_list, List.mem_append] at hf
    rcases hf with hf | hf
    · exact height_root_bound_height_bounds_2 hD0 d 0 _ _ dvd_rfl (total_degree_bounds.of_X_degree_and_hermite d).1 (by simp)
        (coeff_of_X_composition_divisibility _ d) f hf
    · exact height_root_bound_height_bounds_2 hD0 d 0 _ _ dvd_rfl (total_degree_bounds.comp_one_minus_X_degree_hermite d).1 (by simp)
        (coeff_of_neg_X_composition_divisibility _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.height_shift_x ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, existence_bounded_integer_poly (poly_degree_monotone_algebraic_independence_bounding (factorial_expression_upper_bound_by_degree_factorial_bound d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end bounded_height_framework_2.One
