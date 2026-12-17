import Proofs.tower_growth_lattice_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem height_lower_bound_witt_vector_valuation_filtration_3_2 : height_lower_bound_witt_vector_valuation_filtration_3_3 := by
  intro F _ _ n x₀ Y log_height_nonneg_5 ratio_le_sum_cross
  have hS : 0 ≤ normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (nonneg_bounded_height_framework x₀) (div_nonneg (discriminant_log_nonneg_valuation_height_bounds_5 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold defect_at_b normalized_log_discriminant_algebraic_number_theory_minkowski
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end bounded_height_framework_2.witt_vector_valuation_filtration
