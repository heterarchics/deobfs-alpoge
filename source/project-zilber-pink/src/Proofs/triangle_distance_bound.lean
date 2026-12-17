import Proofs.box_convolution_bounds_2

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box

theorem for_large_constant (sum : bilinear_summability_upper_bound) (red : transport_cost_bound_2) : triangle_and_distance_bounds :=
  fun A y z R hR successor_x frobenius_lift_degree_bound_result hy hz => ⟨sum A y z R hR successor_x frobenius_lift_degree_bound_result hy hz, (red A y z R hR successor_x frobenius_lift_degree_bound_result hy hz).1,
    (red A y z R hR successor_x frobenius_lift_degree_bound_result hy hz).2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
