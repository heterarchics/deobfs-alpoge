module
public import Proofs.resultant_separability

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

theorem bundle_2 : iterated_eval_base_case := by
  intro g a
  unfold valuation_height_bounds_4.homogenized_polynomial_value
  simp only [one_pow, mul_one]
  rw [eval_eq_sum_range]

end bounded_height_framework.squarefree_value_density_3
