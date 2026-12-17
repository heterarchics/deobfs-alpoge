module
public import Proofs.cubic_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open MeasureTheory bounded_height_framework.V.algebraic_independence_bounding

namespace ceil_simplification

theorem ceil_simplify_expression (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end ceil_simplification

theorem asymptotic_result_from_lift_moment_bounds (hK : construction_from_C) (hR : ceil_inverse_bound_2) (hT : torus_integration)
    (hC : lift_growth_iteration) : ceil_simplification := by
  intro G G' hG h_factorization_8 n N hN a
  have hbound := hK _ (hR G h_factorization_8)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [ceil_simplification.ceil_simplify_expression] at h
  rw [hT]
  refine h.trans ?_
  unfold coefficient_energy
  gcongr
  exact hC G G' hG n

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
