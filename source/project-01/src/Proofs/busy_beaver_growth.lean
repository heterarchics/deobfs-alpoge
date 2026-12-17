import Proofs.ackermann_growth_bounds_5
import Proofs.homogeneous_vanishing_proportionality
import Proofs.theta_transformations
import Proofs.matrix_eigenvalue_bounds

namespace matrix_quadratic_forms_2

open bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

theorem busy_beaver_growth_bounds : (homogeneous_vanishing_implies_proportionality g_function_bound ∧ uniform_vanishing_bound_height_discriminant_degree_bounds product_nk ∧
      level_denominator_property four_times_factorial_power_bound factorial_of_bound) ∧
    (Computable g_function_bound ∧ (Computable fun x : ℕ × ℕ × ℕ => product_nk x.1 x.2.1 x.2.2) ∧
      Computable four_times_factorial_power_bound ∧ Computable₂ factorial_of_bound) ∧
    ∀ r, 5 ≤ r → (∀ g, g_function_bound g ≤ ack r (g + 5)) ∧ (∀ g N k, product_nk g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, four_times_factorial_power_bound g ≤ ack r (g + 5)) ∧ ∀ g M, factorial_of_bound g M ≤ ack r (g + M + 5) :=
  ⟨⟨homogeneous_vanishing_implies_proportionality_instance, unnamed_matrix_quadratic_forms_2, opaque_composition_denominator_property⟩, computability_bundle,
    fun _ => ackermann_upper_bounds⟩

end matrix_quadratic_forms_2
