module
public import Proofs.rational_function_derivative_2

@[expose] public section

namespace valuation_height_bounds_4

open scoped Polynomial

theorem polynomial_bezout_identity_valuation_height_bounds_5_2 : polynomial_bezout_identity_valuation_height_bounds_5_3 := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have delta_ne_zero_5 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma linear_rational_function_nonzero {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma derivative_of_constant_rational_function {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    rat_func_derivative (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := rat_func_derivative_of_polynomial (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem derivative_of_quadratic_rational_function {L : Type} [Field L] (A B : L) :
    rat_func_derivative (elliptic_curve_polynomial_valuation_height_bounds_5 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold elliptic_curve_polynomial_valuation_height_bounds_5
  rw [rat_func_derivative_add, rat_func_derivative_add, rat_func_derivative_pow, rat_func_derivative_mul, rat_func_derivative_of_X,
    rat_func_derivative_of_constant, rat_func_derivative_of_constant]
  push_cast
  ring

theorem derivative_additive_valuation_height_bounds_5 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    division_polynomial_weierstrass A B (h + k) = division_polynomial_weierstrass A B h + division_polynomial_weierstrass A B k := by
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_add]
  ring

theorem scalar_mul_valuation_height_bounds_5_6 {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    division_polynomial_weierstrass A B (RatFunc.C c * h) = RatFunc.C c * division_polynomial_weierstrass A B h := by
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_smul]
  ring

theorem sub_valuation_height_bounds_5_3 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    division_polynomial_weierstrass A B (h - k) = division_polynomial_weierstrass A B h - division_polynomial_weierstrass A B k := by
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_sub]
  ring

theorem finset_sum_valuation_height_bounds_5_3 {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    division_polynomial_weierstrass A B (∑ i ∈ s, h i) = ∑ i ∈ s, division_polynomial_weierstrass A B (h i) := by
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_finset_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem single_root_partial_fraction_decomposition : single_root_partial_fraction := by
  intro L _ _ A B e
  have kernel_nonzero := linear_rational_function_nonzero e
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_div _ _ kernel_nonzero, rat_func_derivative_neg, derivative_of_constant_rational_function, rat_func_derivative_sub,
    rat_func_derivative_of_X, rat_func_derivative_of_constant]
  unfold elliptic_curve_polynomial_valuation_height_bounds_5
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem nonzero_valuation_height_bounds_5_4 {L : Type} [Field L] (A B : L) : elliptic_curve_polynomial_valuation_height_bounds_5 A B ≠ 0 := by
  have h : elliptic_curve_polynomial_valuation_height_bounds_5 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [elliptic_curve_polynomial_valuation_height_bounds_5, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem division_poly_aeval_derivative_identity : division_poly_aeval_derivative := by
  intro L _ _ A B A' B' I U h_deriv_deriv_eq left_kernel_of_one_minus_eps
  have hf := nonzero_valuation_height_bounds_5_4 A B
  set J := rat_func_derivative I with def_j_eq
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_zero
  have hG : G ≠ 0 := by
    rw [← h_deriv_deriv_eq]
    exact mul_ne_zero hf (pow_ne_zero 2 left_kernel_of_one_minus_eps)
  have h_remaining_8 : rat_func_derivative G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [h_zero, rat_func_derivative_add, rat_func_derivative_add, rat_func_derivative_pow, rat_func_derivative_smul,
      rat_func_derivative_of_constant]
    push_cast
    ring
  have hD := congrArg rat_func_derivative h_deriv_deriv_eq
  rw [rat_func_derivative_mul, rat_func_derivative_pow, derivative_of_quadratic_rational_function, h_remaining_8] at hD
  have hJ2 : rat_func_derivative J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * elliptic_curve_polynomial_valuation_height_bounds_5 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ left_kernel_of_one_minus_eps
    push_cast at hD
    linear_combination hD
  unfold division_polynomial_weierstrass
  rw [rat_func_derivative_mul, rat_func_derivative_div _ _ hG, rat_func_derivative_aeval, h_remaining_8, hJ2]
  rw [← h_deriv_deriv_eq]
  field_simp
  ring

end valuation_height_bounds_4
