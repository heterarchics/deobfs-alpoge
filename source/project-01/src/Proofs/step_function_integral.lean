import Proofs.degree_filtration_bound

open MeasureTheory
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace d_equals_sum_over_steps

theorem ceil_eq_iff_mem_Ioc (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem step_vanishes_outside_range {A : masking_structure} {y : A.M.F} {R : ℕ} (hl : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.degree_2 (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, masking_structure.degree_top_eq_zero_height_and_prime_bounds_2]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, masking_structure.degree_bot_eq_zero_height_and_prime_bounds_2]

theorem step_as_sum_of_indicators_step_function_indicator_integral {A : masking_structure} {y : A.M.F} {R : ℕ} (hl : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (a : ℝ) :
    A.degree_2 (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.degree_2 (y.step i)) a := by
  simp only [Set.indicator_apply, ceil_eq_iff_mem_Ioc, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact step_vanishes_outside_range hl h

theorem integral_of_interval_indicator (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end d_equals_sum_over_steps

theorem step_function_main_result : d_equals_sum_over_steps := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.degree_2 (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [masking_structure.D, funext (d_equals_sum_over_steps.step_as_sum_of_indicators_step_function_indicator_integral hl), integral_finsetSum _ hint]
  simp only [d_equals_sum_over_steps.integral_of_interval_indicator]

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
