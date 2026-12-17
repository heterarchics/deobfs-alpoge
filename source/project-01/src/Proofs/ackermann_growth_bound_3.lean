import Proofs.ackermann_iterate_growth_bounds
import Proofs.bounded_growth_ackermann

namespace bounded_height_framework_2.gaussian_theta_transformations.growth_bound_ackermann

open bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

theorem bound_by_r_function_small {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    pair_function_degree_bound_effective_height_bound_results g n ≤ shifted_ackermann r (g + n) :=
  (bounded_by_ack6 g n).trans (ack_mono_left _ hr)

theorem bound_by_r_function_large {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    four_arg_composite_growth_bound g n M d ≤ shifted_ackermann r (g + n + M + d) :=
  (bounded_by_ack16 g n M d).trans (ack_mono_left _ hr)

end bounded_height_framework_2.gaussian_theta_transformations.growth_bound_ackermann
