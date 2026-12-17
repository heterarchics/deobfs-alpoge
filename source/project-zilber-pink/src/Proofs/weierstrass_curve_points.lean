import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture

open Polynomial WeierstrassCurve.Affine

noncomputable section

section step_function_structure_matrix_step_filtration_foundations

variable {saturation_set : Type*} [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set]

def f (l : saturation_set) : saturation_set[X] := X * (X - 1) * (X - Polynomial.C l)

def a_le_t_minus_invR_times_J_t_eq_one (l : saturation_set) : saturation_set := -(1 + l)

def augmented_label (l : saturation_set) : WeierstrassCurve saturation_set := { a₁ := 0, a₂ := a_le_t_minus_invR_times_J_t_eq_one l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero saturation_set] [DecidableEq saturation_set] in
theorem weierstrass_curve_nonsingular {l : saturation_set} (hl : l ≠ 0) : (augmented_label l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, augmented_label], Or.inl ?_⟩
  simpa [augmented_label] using hl

def origin_point (l : saturation_set) (hl : l ≠ 0) : (augmented_label l).toAffine.Point := .some 0 0 (weierstrass_curve_nonsingular hl)

def witt_index_inr_inr_inr_inl {W : WeierstrassCurve.Affine saturation_set} : W.Point → saturation_set
  | .zero => 0
  | .some x _ _ => x

variable (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point)

abbrev nonzero_points_set : Set (augmented_label l).toAffine.Point := (C : Set (augmented_label l).toAffine.Point) \ {0}

def prime_exponent_existence : ℕ := Nat.card C

def sum_x_coords : saturation_set := ∑ᶠ T ∈ nonzero_points_set l C, witt_index_inr_inr_inr_inl T

def sf : saturation_set := ∑ᶠ T ∈ nonzero_points_set l C, (f l).eval (witt_index_inr_inr_inr_inl T)

def is_clearable_by_scaling : saturation_set[X] := ∏ᶠ T ∈ nonzero_points_set l C, (X - Polynomial.C (witt_index_inr_inr_inr_inl T))

def rational_function_derivative_elliptic_torsion_conjecture (z : RatFunc saturation_set) : RatFunc saturation_set :=
  algebraMap saturation_set[X] (RatFunc saturation_set) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap saturation_set[X] (RatFunc saturation_set) z.denom) ^ 2

def transfer_structure_linear_algebra_transfer : RatFunc saturation_set :=
  algebraMap saturation_set[X] (RatFunc saturation_set) (derivative (is_clearable_by_scaling l C)) /
    ((prime_exponent_existence l C : RatFunc saturation_set) * algebraMap saturation_set[X] (RatFunc saturation_set) (is_clearable_by_scaling l C))

def M (z : RatFunc saturation_set) : RatFunc saturation_set :=
  algebraMap saturation_set[X] (RatFunc saturation_set) (derivative (f l)) * z +
    2 * algebraMap saturation_set[X] (RatFunc saturation_set) (f l) * rational_function_derivative_elliptic_torsion_conjecture z

def sum_deriv_f_eval : saturation_set := ∑ᶠ T ∈ nonzero_points_set l C, (derivative (f l)).eval (witt_index_inr_inr_inr_inl T)

def auxiliary_main : saturation_set :=
  ∑ᶠ T ∈ nonzero_points_set l C, (2 * (f l).eval (witt_index_inr_inr_inr_inl T) + witt_index_inr_inr_inr_inl T * (derivative (f l)).eval (witt_index_inr_inr_inr_inl T))

def g : saturation_set[X] :=
  X ^ 3 + Polynomial.C (a_le_t_minus_invR_times_J_t_eq_one l) * X ^ 2 + Polynomial.C (l - 5 * sum_deriv_f_eval l C) * X +
    Polynomial.C (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * auxiliary_main l C)

def transformed_cubic : saturation_set[X] :=
  (g l C).comp (Polynomial.C (prime_exponent_existence l C : saturation_set) * X - Polynomial.C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) *
    Polynomial.C (1 / (prime_exponent_existence l C : saturation_set) ^ 3)

def Q : saturation_set := (a_le_t_minus_invR_times_J_t_eq_one l ^ 2 - 3 * (l - 5 * sum_deriv_f_eval l C)) / (9 * (prime_exponent_existence l C : saturation_set) ^ 2)

def R : saturation_set :=
  (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 / 27 - a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C) / 3 + (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C - 7 * auxiliary_main l C)) /
    (2 * (prime_exponent_existence l C : saturation_set) ^ 3)

def p : saturation_set := (a_le_t_minus_invR_times_J_t_eq_one l / 3 - sum_x_coords l C) / (prime_exponent_existence l C : saturation_set)

def P : saturation_set := p l C + l

def a : saturation_set := 1 / (2 * l * (l - 1))

def tuple_l_a_P_Q_R : Fin 5 → saturation_set := ![l, a l, P l C, Q l C, R l C]

theorem cubic_polynomial_identity (hn : (prime_exponent_existence l C : saturation_set) ≠ 0) :
    transformed_cubic l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite saturation_set := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [transformed_cubic, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero saturation_set] [DecidableEq saturation_set] in
theorem derivative_commutes_with_ratfunc_map (q : saturation_set[X]) :
    rational_function_derivative_elliptic_torsion_conjecture (algebraMap saturation_set[X] (RatFunc saturation_set) q) = algebraMap saturation_set[X] (RatFunc saturation_set) (derivative q) := by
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

def height_zero_real : mv_poly_fin5 k := 2 * x0_2 k * (x0_2 k - 1) * x1_2 k - 1

def poly_g : mv_poly_fin5 k := x3 k ^ 3 - x4 k ^ 2

def good_function_structure_probabilistic_independence_bounds {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (height_zero_real ℤ) = 0 ∧ aeval y (poly_g ℤ) ≠ 0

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
