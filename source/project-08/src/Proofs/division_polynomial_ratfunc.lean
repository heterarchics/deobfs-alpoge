module
public import Proofs.weierstrass_division_poly
public import Proofs.rational_function_derivative_2

@[expose] public section

namespace valuation_height_bounds_4

noncomputable def division_polynomial_def {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  elliptic_curve_polynomial_valuation_height_bounds_5 A B * rat_func_derivative (division_poly_partial_fractions A B p x) ^ 2 -
    (division_poly_partial_fractions A B p x ^ 3 + RatFunc.C (division_poly_coeff_a A p x) * division_poly_partial_fractions A B p x +
      RatFunc.C (division_poly_coeff_b A B p x))

theorem division_polynomial_vanishes_iff {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    division_poly_cubic_identity A B p x ↔ division_polynomial_def A B p x = 0 := by
  rw [division_polynomial_def, sub_eq_zero]
  rfl

theorem division_polynomial_partial_fraction {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    rat_func_derivative (division_poly_partial_fractions A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [division_poly_partial_fractions, rat_func_derivative_add, rat_func_derivative_of_X, rat_func_derivative_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : rat_func_derivative (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [rat_func_derivative_sub, rat_func_derivative_of_X, rat_func_derivative_of_constant, sub_zero]
  rw [rat_func_derivative_add, rat_func_derivative_div _ _ hs, h2, rat_func_derivative_div _ _ (pow_ne_zero 2 hs),
    rat_func_derivative_of_constant, rat_func_derivative_of_constant, rat_func_derivative_pow, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end valuation_height_bounds_4
