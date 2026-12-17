import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.frame_invariants

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {tree_eval_degree_bound : WeierstrassCurve.Affine F} {matrix_determinant_diophantine_approximation : WeierstrassCurve.Affine K}

def map_3 (X : F → K) (Y : F → F → K)
    (poincare_series_poincare_series_automorphic_2 : ∀ x y, tree_eval_degree_bound.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) : tree_eval_degree_bound.Point → matrix_determinant_diophantine_approximation.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (poincare_series_poincare_series_automorphic_2 x y h)

theorem map_nonsingular_points_zero (X : F → K) (Y : F → F → K)
    (poincare_series_poincare_series_automorphic_2 : ∀ x y, tree_eval_degree_bound.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) :
    map_3 X Y poincare_series_poincare_series_automorphic_2 0 = 0 := rfl

theorem map_nonsingular_points_some (X : F → K) (Y : F → F → K)
    (poincare_series_poincare_series_automorphic_2 : ∀ x y, tree_eval_degree_bound.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y)) (x y : F)
    (h : tree_eval_degree_bound.Nonsingular x y) : map_3 X Y poincare_series_poincare_series_automorphic_2 (.some x y h) = .some (X x) (Y x y) (poincare_series_poincare_series_automorphic_2 x y h) := rfl

theorem map_nonsingular_points_additive [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (poincare_series_poincare_series_automorphic_2 : ∀ x y, tree_eval_degree_bound.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (tree_eval_degree_bound.negY x y) = matrix_determinant_diophantine_approximation.negY (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x))
    (eventually_near_zero_3 : ∀ x1 C0prime_lower_bound parameter_y_at_least_one y2, tree_eval_degree_bound.Equation x1 parameter_y_at_least_one → tree_eval_degree_bound.Equation C0prime_lower_bound y2 →
      ¬(x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = tree_eval_degree_bound.negY C0prime_lower_bound y2) →
      matrix_determinant_diophantine_approximation.slope (X x1) (X C0prime_lower_bound) (Y x1 parameter_y_at_least_one) (Y C0prime_lower_bound y2) = L (tree_eval_degree_bound.slope x1 C0prime_lower_bound parameter_y_at_least_one y2))
    (h_addx_commutes : ∀ x1 C0prime_lower_bound l, X (tree_eval_degree_bound.addX x1 C0prime_lower_bound l) = matrix_determinant_diophantine_approximation.addX (X x1) (X C0prime_lower_bound) (L l))
    (h_prime_lower_bound : ∀ x1 C0prime_lower_bound parameter_y_at_least_one l,
      Y (tree_eval_degree_bound.addX x1 C0prime_lower_bound l) (tree_eval_degree_bound.addY x1 C0prime_lower_bound parameter_y_at_least_one l) = matrix_determinant_diophantine_approximation.addY (X x1) (X C0prime_lower_bound) (Y x1 parameter_y_at_least_one) (L l))
    (P Q : tree_eval_degree_bound.Point) : map_3 X Y poincare_series_poincare_series_automorphic_2 (P + Q) = map_3 X Y poincare_series_poincare_series_automorphic_2 P + map_3 X Y poincare_series_poincare_series_automorphic_2 Q := by
  rcases P with _ | ⟨x1, parameter_y_at_least_one, h1⟩ <;> rcases Q with _ | ⟨C0prime_lower_bound, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = tree_eval_degree_bound.negY C0prime_lower_bound y2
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
      rw [eventually_near_zero_3 x1 C0prime_lower_bound parameter_y_at_least_one y2 h1.1 h2.1 hxy, h_addx_commutes, h_prime_lower_bound]
      exact ⟨rfl, rfl⟩

theorem map_nonsingular_points_injective (X : F → K) (Y : F → F → K)
    (poincare_series_poincare_series_automorphic_2 : ∀ x y, tree_eval_degree_bound.Nonsingular x y → matrix_determinant_diophantine_approximation.Nonsingular (X x) (Y x y))
    (h_x_injective : Function.Injective X) (injective_y : ∀ x, Function.Injective (Y x)) :
    Function.Injective (map_3 X Y poincare_series_poincare_series_automorphic_2) := by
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
