import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture

open Polynomial WeierstrassCurve.Affine

noncomputable section

section step_function_structure_matrix_step_filtration_foundations

variable {product_finite_type : Type*} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

def f (l : product_finite_type) : product_finite_type[X] := X * (X - 1) * (X - Polynomial.C l)

def a_le_t_minus_invR_times_J_t_eq_one (l : product_finite_type) : product_finite_type := -(1 + l)

def augmented_label (l : product_finite_type) : WeierstrassCurve product_finite_type := { a₁ := 0, a₂ := a_le_t_minus_invR_times_J_t_eq_one l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero product_finite_type] [DecidableEq product_finite_type] in
theorem weierstrass_curve_nonsingular {l : product_finite_type} (hl : l ≠ 0) : (augmented_label l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, augmented_label], Or.inl ?_⟩
  simpa [augmented_label] using hl

def origin_point (l : product_finite_type) (hl : l ≠ 0) : (augmented_label l).toAffine.Point := .some 0 0 (weierstrass_curve_nonsingular hl)

def X_sub_C_ne_zero_2 {W : WeierstrassCurve.Affine product_finite_type} : W.Point → product_finite_type
  | .zero => 0
  | .some x _ _ => x

variable (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point)

abbrev nonzero_points_set : Set (augmented_label l).toAffine.Point := (C : Set (augmented_label l).toAffine.Point) \ {0}

def to_fin_conversion : ℕ := Nat.card C

def sum_x_coords : product_finite_type := ∑ᶠ T ∈ nonzero_points_set l C, X_sub_C_ne_zero_2 T

def sf : product_finite_type := ∑ᶠ T ∈ nonzero_points_set l C, (f l).eval (X_sub_C_ne_zero_2 T)

def product_linear_factors_elliptic_torsion_conjecture : product_finite_type[X] := ∏ᶠ T ∈ nonzero_points_set l C, (X - Polynomial.C (X_sub_C_ne_zero_2 T))

def rational_function_derivative_elliptic_torsion_conjecture (z : RatFunc product_finite_type) : RatFunc product_finite_type :=
  algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap product_finite_type[X] (RatFunc product_finite_type) z.denom) ^ 2

def fiber_weighted_sum : RatFunc product_finite_type :=
  algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (product_linear_factors_elliptic_torsion_conjecture l C)) /
    ((to_fin_conversion l C : RatFunc product_finite_type) * algebraMap product_finite_type[X] (RatFunc product_finite_type) (product_linear_factors_elliptic_torsion_conjecture l C))

def M (z : RatFunc product_finite_type) : RatFunc product_finite_type :=
  algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) * z +
    2 * algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) * rational_function_derivative_elliptic_torsion_conjecture z

def sum_deriv_f_eval : product_finite_type := ∑ᶠ T ∈ nonzero_points_set l C, (derivative (f l)).eval (X_sub_C_ne_zero_2 T)

def sum_2f_plus_x_deriv : product_finite_type :=
  ∑ᶠ T ∈ nonzero_points_set l C, (2 * (f l).eval (X_sub_C_ne_zero_2 T) + X_sub_C_ne_zero_2 T * (derivative (f l)).eval (X_sub_C_ne_zero_2 T))

def g : product_finite_type[X] :=
  X ^ 3 + Polynomial.C (a_le_t_minus_invR_times_J_t_eq_one l) * X ^ 2 + Polynomial.C (l - 5 * sum_deriv_f_eval l C) * X +
    Polynomial.C (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * sum_2f_plus_x_deriv l C)

def transformed_cubic : product_finite_type[X] :=
  (g l C).comp (Polynomial.C (to_fin_conversion l C : product_finite_type) * X - Polynomial.C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) *
    Polynomial.C (1 / (to_fin_conversion l C : product_finite_type) ^ 3)

def Q : product_finite_type := (a_le_t_minus_invR_times_J_t_eq_one l ^ 2 - 3 * (l - 5 * sum_deriv_f_eval l C)) / (9 * (to_fin_conversion l C : product_finite_type) ^ 2)

def R : product_finite_type :=
  (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 / 27 - a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C) / 3 + (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * sum_2f_plus_x_deriv l C)) /
    (2 * (to_fin_conversion l C : product_finite_type) ^ 3)

def p : product_finite_type := (a_le_t_minus_invR_times_J_t_eq_one l / 3 - sum_x_coords l C) / (to_fin_conversion l C : product_finite_type)

def P : product_finite_type := p l C + l

def a : product_finite_type := 1 / (2 * l * (l - 1))

def tuple_l_a_P_Q_R : Fin 5 → product_finite_type := ![l, a l, P l C, Q l C, R l C]

theorem cubic_polynomial_identity (hn : (to_fin_conversion l C : product_finite_type) ≠ 0) :
    transformed_cubic l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite product_finite_type := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [transformed_cubic, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero product_finite_type] [DecidableEq product_finite_type] in
theorem derivative_commutes_with_ratfunc_map (q : product_finite_type[X]) :
    rational_function_derivative_elliptic_torsion_conjecture (algebraMap product_finite_type[X] (RatFunc product_finite_type) q) = algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative q) := by
  simp [rational_function_derivative_elliptic_torsion_conjecture, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end step_function_structure_matrix_step_filtration_foundations

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev mv_poly_fin5 : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := mv_poly_fin5 ℤ

def x0_2 : mv_poly_fin5 k := X 0
def x1_2 : mv_poly_fin5 k := X 1
def x2 : mv_poly_fin5 k := X 2
def x3 : mv_poly_fin5 k := X 3
def x4 : mv_poly_fin5 k := X 4

def e : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k) :=
  (x2 k ^ 2 - x3 k) • pderiv 2 + (4 * (x2 k * x3 k - x4 k)) • pderiv 3 +
    (6 * (x2 k * x4 k - x3 k ^ 2)) • pderiv 4

def h : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k) :=
  (2 * x2 k) • pderiv 2 + (4 * x3 k) • pderiv 3 + (6 * x4 k) • pderiv 4

def d_dx2 : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k) := pderiv 2

def discriminant_coeff : mv_poly_fin5 k := x1_2 k * x0_2 k * (x0_2 k - 1)

def D : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k) :=
  pderiv 0 - (2 * x1_2 k ^ 2 * (2 * x0_2 k - 1)) • pderiv 1 + x1_2 k • e k + discriminant_coeff k • d_dx2 k

def poly_f : mv_poly_fin5 k := 2 * x0_2 k * (x0_2 k - 1) * x1_2 k - 1

def poly_g : mv_poly_fin5 k := x3 k ^ 3 - x4 k ^ 2

def good_function_structure_probabilistic_independence_bounds {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (poly_f ℤ) = 0 ∧ aeval y (poly_g ℤ) ≠ 0

theorem D_var0_eq_one : D k (x0_2 k) = 1 := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem D_coeff_eq_neg : D k (x1_2 k) = -(2 * x1_2 k ^ 2 * (2 * x0_2 k - 1)) := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem D_x_eq_formula : D k (x2 k) = x1_2 k * (x2 k ^ 2 - x3 k) + discriminant_coeff k := by
  simp [D, e, d_dx2, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem D_y_eq_formula : D k (x3 k) = x1_2 k * (4 * (x2 k * x3 k - x4 k)) := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem D_z_eq_formula : D k (x4 k) = x1_2 k * (6 * (x2 k * x4 k - x3 k ^ 2)) := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

end Ring

end

end elliptic_torsion_conjecture
