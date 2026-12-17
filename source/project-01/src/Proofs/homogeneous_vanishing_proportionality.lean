import Proofs.growth_bound_functions
import Proofs.homogeneous_vanishing_scalar

namespace matrix_quadratic_forms_2

open bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

theorem homogeneous_vanishing_implies_proportionality_instance : homogeneous_vanishing_implies_proportionality g_function_bound := fun g => ⟨by
  unfold g_function_bound
  positivity, fun _ h _ _ => homogeneous_poly_vanishing_implies_scalar h two_ne_zero even_two⟩

end matrix_quadratic_forms_2
