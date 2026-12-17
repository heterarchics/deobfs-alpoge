module
public import Proofs.bivariate_wronskian_recurrence

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S]

private theorem is_additive_linear_recurrence_and_polynomial_bounds (u v : R[X][Y]) : unary_op (u + v) = unary_op u + unary_op v := by
  simp only [unary_op, map_add]

private theorem on_monomial (n : ℕ) (a : R[X]) : unary_op (monomial n a) = monomial n (derivative a) := by
  rw [unary_op, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem coeff_equals_derivative (u : R[X][Y]) (j : ℕ) : (unary_op u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [is_additive_linear_recurrence_and_polynomial_bounds, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [on_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem partial_derivative_add_linear_recurrence_and_polynomial_bounds (u v : R[X][Y]) : unary_op (u + v) = unary_op u + unary_op v :=
  is_additive_linear_recurrence_and_polynomial_bounds u v

theorem partial_derivative_sub_linear_recurrence_and_polynomial_bounds (u v : R[X][Y]) : unary_op (u - v) = unary_op u - unary_op v := by
  ext1 j; simp [coeff_equals_derivative]

theorem partial_derivative_mul_linear_recurrence_and_polynomial_bounds (u v : R[X][Y]) : unary_op (u * v) = unary_op u * v + u * unary_op v := by
  simp only [unary_op, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem partial_derivative_const_linear_recurrence_and_polynomial_bounds (q : R[X]) : unary_op (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [coeff_equals_derivative, coeff_C, coeff_C]; split_ifs <;> simp

theorem partial_derivative_Y_is_zero : unary_op (Y : R[X][Y]) = 0 := by
  ext1 j; rw [coeff_equals_derivative, coeff_X, coeff_zero]; split_ifs <;> simp

theorem partial_derivative_map_commute (f : R →+* S) (u : R[X][Y]) :
    unary_op (u.map (mapRingHom f)) = (unary_op u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, coeff_equals_derivative, coeff_equals_derivative, coeff_map]
  exact derivative_map _ _

theorem add_linear_recurrence_and_polynomial_bounds_3 (G u v : R[X][Y]) : binary_op G (u + v) = binary_op G u + binary_op G v := by
  simp only [binary_op, partial_derivative_add_linear_recurrence_and_polynomial_bounds, derivative_add]; ring

theorem sub_linear_recurrence_and_polynomial_bounds_3 (G u v : R[X][Y]) : binary_op G (u - v) = binary_op G u - binary_op G v := by
  simp only [binary_op, partial_derivative_sub_linear_recurrence_and_polynomial_bounds, derivative_sub]; ring

theorem mul_linear_recurrence_and_polynomial_bounds_3 (G u v : R[X][Y]) : binary_op G (u * v) = binary_op G u * v + u * binary_op G v := by
  simp only [binary_op, partial_derivative_mul_linear_recurrence_and_polynomial_bounds, derivative_mul]; ring

theorem self_is_zero (G : R[X][Y]) : binary_op G G = 0 := by
  simp only [binary_op]; ring

theorem const_linear_recurrence_and_polynomial_bounds (G : R[X][Y]) (q : R[X]) : binary_op G (C q) = derivative G * C (derivative q) := by
  simp [binary_op, partial_derivative_const_linear_recurrence_and_polynomial_bounds]

theorem map_commute_linear_recurrence_and_polynomial_bounds_2 (f : R →+* S) (G u : R[X][Y]) :
    binary_op (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (binary_op G u).map (mapRingHom f) := by
  simp only [binary_op, Polynomial.map_sub, Polynomial.map_mul, derivative_map, partial_derivative_map_commute]

theorem map_commute_linear_recurrence_and_polynomial_bounds_3 (f : R →+* S) (G d a : R[X][Y]) :
    ternary_op (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (ternary_op G d a).map (mapRingHom f) := by
  simp only [ternary_op, map_commute_linear_recurrence_and_polynomial_bounds_2, Polynomial.map_sub, Polynomial.map_mul]

private theorem partial_derivative_smul (c : R) (u : R[X][Y]) : unary_op (c • u) = c • unary_op u := by
  ext1 j; simp [coeff_equals_derivative]

private theorem smul_linear_recurrence_and_polynomial_bounds_2 (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    binary_op G (c • u) = c • binary_op G u := by
  simp only [binary_op, partial_derivative_smul, derivative_smul, smul_sub, mul_smul_comm]

private theorem finset_sum_linear_recurrence_and_polynomial_bounds_3 {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    binary_op G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • binary_op G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binary_op, unary_op, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_linear_recurrence_and_polynomial_bounds_3, smul_linear_recurrence_and_polynomial_bounds_2, ih]

theorem iterated_wronskian_is_linear_in_second_argument {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    ternary_op G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • ternary_op G d (v a) := by
  rw [ternary_op, finset_sum_linear_recurrence_and_polynomial_bounds_3, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ternary_op, smul_sub, mul_smul_comm, smul_mul_assoc]

private def chain_of_boxes [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (unary_op u) * d x + aevalAeval x y (derivative u) * d y

theorem derivation_aeval_formula_linear_recurrence_and_polynomial_bounds [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (unary_op u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], chain_of_boxes d x y p → chain_of_boxes d x y q → chain_of_boxes d x y (p * q) := by
    intro p q hp hq
    simp only [chain_of_boxes] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, partial_derivative_mul_linear_recurrence_and_polynomial_bounds, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have bound_add_diophantine_approximation_bounds_7 : ∀ p q : R[X][Y], chain_of_boxes d x y p → chain_of_boxes d x y q → chain_of_boxes d x y (p + q) := by
    intro p q hp hq
    simp only [chain_of_boxes] at hp hq ⊢
    rw [map_add, map_add, hp, hq, partial_derivative_add_linear_recurrence_and_polynomial_bounds, derivative_add]
    simp only [map_add]
    ring
  have intro_hypothesis_7 : ∀ r : R, chain_of_boxes d x y (C (C r)) := by
    intro r
    simp [chain_of_boxes, partial_derivative_const_linear_recurrence_and_polynomial_bounds]
  have hX : chain_of_boxes d x y (C X) := by
    simp [chain_of_boxes, partial_derivative_const_linear_recurrence_and_polynomial_bounds]
  have hY : chain_of_boxes d x y Y := by
    simp [chain_of_boxes, partial_derivative_Y_is_zero]
  have hC : ∀ a : R[X], chain_of_boxes d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact intro_hypothesis_7 r
    | add p q hp hq => rw [C_add]; exact bound_add_diophantine_approximation_bounds_7 _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : chain_of_boxes d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact bound_add_diophantine_approximation_bounds_7 _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem wronskian_bivariate_evaluation_identity_under_vanishing [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (binary_op G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := derivation_aeval_formula_linear_recurrence_and_polynomial_bounds d x y u
  have h := derivation_aeval_formula_linear_recurrence_and_polynomial_bounds d x y G
  rw [hG, map_zero] at h
  simp only [binary_op, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
