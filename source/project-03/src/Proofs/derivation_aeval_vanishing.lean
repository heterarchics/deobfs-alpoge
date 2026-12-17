module
public import Proofs.frobenius_lift_witt

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] {red : A →+* K}

omit [Algebra k K] in
theorem p_semiderivation.derivation_aeval_derivative_identity {D : A → K} (hD : p_semiderivation p k red D) {x : A} (hx : D x = 0) (y : A)
    (Q : (witt_vector_length_two p k)[X][Y]) : D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have d_additive : ∀ u v, D (u + v) = D u + D v := hD.map_add
  have h_map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u := hD.map_mul
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : K, (a + b) ^ p = a ^ p + b ^ p := fun a b => add_pow_char (x := a) (y := b) (p := p)
  have hC : ∀ a : (witt_vector_length_two p k)[X], D (aeval x a) = 0 := by
    intro a
    induction a using Polynomial.induction_on with
    | C l => rw [aeval_C]; exact hD.map_algebraMap l
    | add f g hf hg => rw [_root_.map_add, d_additive, hf, hg, add_zero]
    | monomial n l ih =>
      rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X, h_map_mul, hx, ih, mul_zero, mul_zero, add_zero]
  have hmul : ∀ Q R : (witt_vector_length_two p k)[X][Y],
      D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y →
      D (aevalAeval x y R) = red (aevalAeval x y (derivative R)) ^ p * D y →
      D (aevalAeval x y (Q * R)) = red (aevalAeval x y (derivative (Q * R))) ^ p * D y := by
    intro Q R hQ hR
    rw [_root_.map_mul, h_map_mul, hQ, hR, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul,
      _root_.map_add, bound_add_diophantine_approximation_bounds_7, _root_.map_mul, _root_.map_mul,
      mul_pow, mul_pow]
    ring
  induction Q using Polynomial.induction_on with
  | C a =>
    rw [aevalAeval_C, hC, derivative_C, map_zero, map_zero, zero_pow hp, zero_mul]
  | add f g hf hg =>
    rw [_root_.map_add, d_additive, hf, hg, derivative_add, _root_.map_add, _root_.map_add, bound_add_diophantine_approximation_bounds_7, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    refine hmul _ _ ih ?_
    rw [derivative_X, map_one, map_one, one_pow, one_mul, aevalAeval_Y]

omit [Algebra k K] in
theorem p_semiderivation.derivation_vanishes_under_generation {D : A → K} (hD : p_semiderivation p k red D) {x y : A} (hx : D x = 0)
    {G : (witt_vector_length_two p k)[X][Y]} (hG : aevalAeval x y G = 0) (hG' : red (aevalAeval x y (derivative G)) ≠ 0)
    (hgen : ∀ u : A, ∃ Q Q' : (witt_vector_length_two p k)[X][Y], red (aevalAeval x y Q') ≠ 0 ∧
      u * aevalAeval x y Q' = aevalAeval x y Q) (u : A) : D u = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hy : D y = 0 := by
    have h := hD.derivation_aeval_derivative_identity hx y G
    rw [hG] at h
    have h0 : D 0 = 0 := by
      have h2 := hD.map_add 0 0
      rw [add_zero] at h2
      exact left_eq_add.mp h2
    rw [h0, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero p hG')
  obtain ⟨Q, Q', hQ', u_q_eq_n_plus_one⟩ := hgen u
  have h := hD.map_mul u (aevalAeval x y Q')
  rw [u_q_eq_n_plus_one, hD.derivation_aeval_derivative_identity hx y Q, hD.derivation_aeval_derivative_identity hx y Q', hy] at h
  simp only [mul_zero, zero_add] at h
  rw [eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero p hQ')

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
