module
public import Proofs.theta_series_modular_lift
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

namespace pentagonal_number_series

theorem pentagonal_series_int_to_complex (m : ℕ) :
    (PowerSeries.pentagonalSeries ℂ).coeff m =
      ((PowerSeries.pentagonalSeries ℤ).coeff m : ℂ) := by
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm,
      PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]

end pentagonal_number_series

theorem euler_product_coefficient_existence_main : pentagonal_number_series := by
  refine ⟨fun m => (PowerSeries.pentagonalSeries ℤ).coeff m, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · have h : pentagonal 0 = 0 := by simp [pentagonal_def]
    show (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1
    conv_lhs => rw [← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => ?_
    rw [← pentagonal_number_series.pentagonal_series_int_to_complex, norm_mul, norm_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      simp [Int.coe_negOnePow]
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm]
  · have h := hasSum_eulerFunction_pentagonalSeries hq
    rw [eulerFunction_eq_tprod hq] at h
    simpa only [pentagonal_number_series.pentagonal_series_int_to_complex] using h

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
