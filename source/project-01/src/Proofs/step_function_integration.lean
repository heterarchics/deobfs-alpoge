import Proofs.metric_scale_bounds

open MeasureTheory
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace step_function_integration

theorem step_constant_on_unit_interval {A : masking_structure} {y : A.M.F} {R : ℕ} (hl : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem integral_of_step_function_step_function_integration {A : masking_structure} {y : A.M.F} {R : ℕ} (hl : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.degree_2 (y.step a) = -A.degree_2 (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a ha => by rw [step_constant_on_unit_interval hl l ha], setIntegral_const]
  simp

end step_function_integration

theorem step_shift_dimension_bound_alias : step_function_integration := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.degree_2 (y.step a) := fun a => neg_nonneg.2 (A.nonpositive_on (hy.2 a))
  calc -A.degree_2 (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.degree_2 (y.step a) := (step_function_integration.integral_of_step_function_step_function_integration hl l).symm
    _ ≤ ∫ a, -A.degree_2 (y.step a) := setIntegral_le_integral (A.degree_step_integrable_height_and_prime_bounds_2 hy).neg (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [masking_structure.D, integral_neg]

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
