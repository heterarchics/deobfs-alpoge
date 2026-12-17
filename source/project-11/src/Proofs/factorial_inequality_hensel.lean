import Proofs.poly_map_operation_commute
import Proofs.total_degree_bounds
import Proofs.divisibility_height_bound
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open bounded_height_framework
namespace divisibility_height_bounds_2
open Polynomial bounded_height_framework.V.algebraic_independence_bounding height_bounds

theorem coeff_x_bound (D d : ℕ) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D 0 (3 * d + 2) ((monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (3 * d + 2) Q := by
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 2 * d + 1)
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (g := 2 * d)
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := d * 1) (by omega) ?_)
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds _ _ fun j _ => ?_)))
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable (σ :=
        Option (Fin d)) none) d
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound
                (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _) _))
  have is_unit_preserved_under_ring_map : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_preserved_under_ring_map, coeff_map]

theorem coeff_comp_neg_one_x_bound (D d : ℕ) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D 0 (3 * d + 2) (((-1) ^ d *
      (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height
        (by norm_num)) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
  have hQ : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (3 * d + 2) Q := by
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 0 + (3 * d + 2)) (by omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (g := 0) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height
            (by simp)) ?_)
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (g := 3 * d + 1)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := d * 2) (by omega) ?_)
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds _ _ fun j _ => ?_))
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound h1 d
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound h1 _))
  have is_unit_preserved_under_ring_map : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, monic_poly_from_coeffs_hensel_lift_main_2, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_preserved_under_ring_map, coeff_map]

theorem implies_factorial_inequality_bounds {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent b F) :
    number_field_height_closure.size_constraints 2 b F := h

theorem thirteen_pow_le_factorial_sq_factorial_inequality_bounds (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_inequality_lower_bound (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ degree_factorial_bound d := by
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

open divisibility_height_bounds_2 height_bounds in
theorem main_theorem_6 : divisibility_height_bounds_2 := by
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
        (coeff_x_bound _ d) f hf
    · exact subresultant_chain_height_bound hD0 d 0 _ _ dvd_rfl (total_degree_bounds.complement_determinant_degree d).1 (by simp)
        (coeff_comp_neg_one_x_bound _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.predicate_increment_exponent ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, implies_factorial_inequality_bounds (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (factorial_inequality_lower_bound d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
