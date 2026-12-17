import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.frame_invariants

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {tau_le_W : WeierstrassCurve.Affine F} {matrix_determinant_diophantine_approximation : WeierstrassCurve.Affine K}

def map_3 (X : F → K) (Y : F → F → K)
    (compact_support_fderiv_norm : ∀ x y, tau_le_W.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) : tau_le_W.Point → matrix_determinant_diophantine_approximation.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (compact_support_fderiv_norm x y h)

theorem map_nonsingular_points_zero (X : F → K) (Y : F → F → K)
    (compact_support_fderiv_norm : ∀ x y, tau_le_W.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) :
    map_3 X Y compact_support_fderiv_norm 0 = 0 := rfl

theorem map_nonsingular_points_some (X : F → K) (Y : F → F → K)
    (compact_support_fderiv_norm : ∀ x y, tau_le_W.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) (x y : F)
    (h : tau_le_W.Nonsingular x y) : map_3 X Y compact_support_fderiv_norm (.some x y h) = .some (X x) (Y x y) (compact_support_fderiv_norm x y h) := rfl

theorem map_nonsingular_points_additive [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (compact_support_fderiv_norm : ∀ x y, tau_le_W.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (tau_le_W.negY x y) = matrix_determinant_diophantine_approximation.negY (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x))
    (eventually_near_zero_2 : ∀ x1 C0prime_lower_bound parameter_y_at_least_one y2, tau_le_W.Equation x1 parameter_y_at_least_one → tau_le_W.Equation C0prime_lower_bound y2 →
      ¬(x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = tau_le_W.negY C0prime_lower_bound y2) →
      matrix_determinant_diophantine_approximation.slope (X x1) (X C0prime_lower_bound) (Y x1 parameter_y_at_least_one) (Y C0prime_lower_bound y2) = L (tau_le_W.slope x1 C0prime_lower_bound parameter_y_at_least_one y2))
    (h_addx_commutes : ∀ x1 C0prime_lower_bound l, X (tau_le_W.addX x1 C0prime_lower_bound l) = matrix_determinant_diophantine_approximation.addX (X x1) (X C0prime_lower_bound) (L l))
    (h_prime_lower_bound : ∀ x1 C0prime_lower_bound parameter_y_at_least_one l,
      Y (tau_le_W.addX x1 C0prime_lower_bound l) (tau_le_W.addY x1 C0prime_lower_bound parameter_y_at_least_one l) = matrix_determinant_diophantine_approximation.addY (X x1) (X C0prime_lower_bound) (Y x1 parameter_y_at_least_one) (L l))
    (P Q : tau_le_W.Point) : map_3 X Y compact_support_fderiv_norm (P + Q) = map_3 X Y compact_support_fderiv_norm P + map_3 X Y compact_support_fderiv_norm Q := by
  rcases P with _ | ⟨x1, parameter_y_at_least_one, h1⟩ <;> rcases Q with _ | ⟨C0prime_lower_bound, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = tau_le_W.negY C0prime_lower_bound y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, map_nonsingular_points_some, map_nonsingular_points_some,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X C0prime_lower_bound ∧ Y x1 parameter_y_at_least_one = matrix_determinant_diophantine_approximation.negY (X C0prime_lower_bound) (Y C0prime_lower_bound y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := h_x_injective hx
        subst hx'
        exact hxy ⟨rfl, injective_y x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, map_nonsingular_points_some, map_nonsingular_points_some, map_nonsingular_points_some, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [eventually_near_zero_2 x1 C0prime_lower_bound parameter_y_at_least_one y2 h1.1 h2.1 hxy, h_addx_commutes, h_prime_lower_bound]
      exact ⟨rfl, rfl⟩

theorem map_nonsingular_points_injective (X : F → K) (Y : F → F → K)
    (compact_support_fderiv_norm : ∀ x y, tau_le_W.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x)) :
    Function.Injective (map_3 X Y compact_support_fderiv_norm) := by
  rintro (_ | ⟨x1, parameter_y_at_least_one, h1⟩) (_ | ⟨C0prime_lower_bound, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [map_nonsingular_points_some, Point.some.injEq] at h
    have hx := h_x_injective h.1
    subst hx
    have hy := injective_y x1 h.2
    subst hy
    rfl

end elliptic_torsion_conjecture.C.frame_invariants
