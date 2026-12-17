module
public import Proofs.integral_point_heights
public import Proofs.height_field_extension_3
public import Proofs.elliptic_curve_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

theorem height_properties_and_invariance_integral : height_properties_and_invariance := by
  obtain ⟨C, hC, h⟩ := elliptic_curve_height_bound_theorem
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨nonneg_integral_point_heights a b x, (h F a b x y hy hΔ).1,
    fun u hu => scaling_invariance_integral_point_heights hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := logHeight_invariant_under_field_embedding f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [normalized_log_height_integral_point_heights]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end valuation_height_bounds_3.Integral
