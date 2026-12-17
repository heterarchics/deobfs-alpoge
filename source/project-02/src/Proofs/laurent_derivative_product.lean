import Mathlib

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.laurent_derivative_product_rule

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff_laurent_series_map_coefficients (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def laurent_derivative_times_single (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma coeff_mul_index_eq (f : R⸨X⸩) (n : ℤ) : (laurent_derivative_times_single f).coeff n = (n : R) * f.coeff n := by
  rw [laurent_derivative_times_single, HahnSeries.coeff_single_mul, one_mul, laurent_derivative_coeff_laurent_series_map_coefficients]
  simp

private lemma support_subset_of_index_mul (f : R⸨X⸩) : (laurent_derivative_times_single f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeff_mul_index_eq, h, mul_zero]

private lemma index_mul_leibniz (f g : R⸨X⸩) : laurent_derivative_times_single (f * g) = laurent_derivative_times_single f * g + f * laurent_derivative_times_single g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_mul_index_eq,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_subset_of_index_mul f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_subset_of_index_mul g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_mul_index_eq, coeff_mul_index_eq, ← hij.2.2]
  push_cast
  ring

private lemma derivative_of_polynomial_identity (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * laurent_derivative_times_single f := by
  rw [laurent_derivative_times_single, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurent_derivative_mul (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [derivative_of_polynomial_identity (f * g), index_mul_leibniz, derivative_of_polynomial_identity f, derivative_of_polynomial_identity g]
  ring

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.laurent_derivative_product_rule
