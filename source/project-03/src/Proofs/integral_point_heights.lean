module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

variable {F : Type} [Field F] [NumberField F]

theorem nonneg_integral_point_heights (a b x : F) : 0 ≤ normalized_log_height_integral_point_heights a b x := by
  unfold normalized_log_height_integral_point_heights
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem scaling_invariance_integral_point_heights {u : F} (hu : u ≠ 0) (a b x : F) :
    normalized_log_height_integral_point_heights (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = normalized_log_height_integral_point_heights a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [normalized_log_height_integral_point_heights, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end valuation_height_bounds_3.Integral
