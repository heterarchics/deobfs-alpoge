module
public import Proofs.unit_power_series_coeff
public import Proofs.p_adjointness_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

theorem opaque_theorem_instance_3 : log_derivative_product_of_units := by
  intro A _ ι s a k e u hk hu
  rw [log_derivative_factorization, log_derivative_finite_product]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, log_coefficient_of_unit_one_minus_cXk (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end valuation_height_bounds_4
