import Proofs.box_convolution_bounds_2

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box

theorem box_membership_triangle_distance_bound (sum : bilinear_summability_upper_bound) (red : transport_cost_bound_2) : triangle_and_distance_bounds :=
  fun A y z R hR successor_x cubic_polynomial_log_height_main_inequality hy hz => ⟨sum A y z R hR successor_x cubic_polynomial_log_height_main_inequality hy hz, (red A y z R hR successor_x cubic_polynomial_log_height_main_inequality hy hz).1,
    (red A y z R hR successor_x cubic_polynomial_log_height_main_inequality hy hz).2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
