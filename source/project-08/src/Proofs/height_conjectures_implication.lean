module
public import Proofs.bounded_log_height
public import Proofs.bounded_polynomial_height

@[expose] public section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Module

theorem implies_height_conjectures_and_cross_ratio : bounded_log_height_finite := by
  intro d J
  obtain ⟨k, hk⟩ := bounded_height_framework.V.main_estimates_and_descent.bounded_height_elements_finite_count_step d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end bounded_height_framework.height_conjectures_and_cross_ratio
