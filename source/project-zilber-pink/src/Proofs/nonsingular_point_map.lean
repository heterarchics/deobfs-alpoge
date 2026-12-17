import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.frame_invariants

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {ax_schining_main : WeierstrassCurve.Affine F} {matrix_determinant_diophantine_approximation : WeierstrassCurve.Affine K}

def map_2 (X : F → K) (Y : F → F → K)
    (subgroup_finiteness_property_base : ∀ x y, ax_schining_main.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) : ax_schining_main.Point → matrix_determinant_diophantine_approximation.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (subgroup_finiteness_property_base x y h)

theorem map_nonsingular_points_zero (X : F → K) (Y : F → F → K)
    (subgroup_finiteness_property_base : ∀ x y, ax_schining_main.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) :
    map_2 X Y subgroup_finiteness_property_base 0 = 0 := rfl

theorem map_nonsingular_points_some (X : F → K) (Y : F → F → K)
    (subgroup_finiteness_property_base : ∀ x y, ax_schining_main.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) (x y : F)
    (h : ax_schining_main.Nonsingular x y) : map_2 X Y subgroup_finiteness_property_base (.some x y h) = .some (X x) (Y x y) (subgroup_finiteness_property_base x y h) := rfl

theorem map_nonsingular_points_additive [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (subgroup_finiteness_property_base : ∀ x y, ax_schining_main.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (ax_schining_main.negY x y) = matrix_determinant_diophantine_approximation.negY (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x))
    (eventually_near_zero_2 : ∀ x1 c0_prime_bound one_le_y_x y2, ax_schining_main.Equation x1 one_le_y_x → ax_schining_main.Equation c0_prime_bound y2 →
      ¬(x1 = c0_prime_bound ∧ one_le_y_x = ax_schining_main.negY c0_prime_bound y2) →
      matrix_determinant_diophantine_approximation.slope (X x1) (X c0_prime_bound) (Y x1 one_le_y_x) (Y c0_prime_bound y2) = L (ax_schining_main.slope x1 c0_prime_bound one_le_y_x y2))
    (h_addx_commutes : ∀ x1 c0_prime_bound l, X (ax_schining_main.addX x1 c0_prime_bound l) = matrix_determinant_diophantine_approximation.addX (X x1) (X c0_prime_bound) (L l))
    (h_prime_lower_bound : ∀ x1 c0_prime_bound one_le_y_x l,
      Y (ax_schining_main.addX x1 c0_prime_bound l) (ax_schining_main.addY x1 c0_prime_bound one_le_y_x l) = matrix_determinant_diophantine_approximation.addY (X x1) (X c0_prime_bound) (Y x1 one_le_y_x) (L l))
    (P Q : ax_schining_main.Point) : map_2 X Y subgroup_finiteness_property_base (P + Q) = map_2 X Y subgroup_finiteness_property_base P + map_2 X Y subgroup_finiteness_property_base Q := by
  rcases P with _ | ⟨x1, one_le_y_x, h1⟩ <;> rcases Q with _ | ⟨c0_prime_bound, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = c0_prime_bound ∧ one_le_y_x = ax_schining_main.negY c0_prime_bound y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, map_nonsingular_points_some, map_nonsingular_points_some,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X c0_prime_bound ∧ Y x1 one_le_y_x = matrix_determinant_diophantine_approximation.negY (X c0_prime_bound) (Y c0_prime_bound y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := h_x_injective hx
        subst hx'
        exact hxy ⟨rfl, injective_y x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, map_nonsingular_points_some, map_nonsingular_points_some, map_nonsingular_points_some, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [eventually_near_zero_2 x1 c0_prime_bound one_le_y_x y2 h1.1 h2.1 hxy, h_addx_commutes, h_prime_lower_bound]
      exact ⟨rfl, rfl⟩

theorem map_nonsingular_points_injective (X : F → K) (Y : F → F → K)
    (subgroup_finiteness_property_base : ∀ x y, ax_schining_main.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x)) :
    Function.Injective (map_2 X Y subgroup_finiteness_property_base) := by
  rintro (_ | ⟨x1, one_le_y_x, h1⟩) (_ | ⟨c0_prime_bound, y2, h2⟩) h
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
