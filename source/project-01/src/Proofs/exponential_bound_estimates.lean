import Proofs.bounded_growth_ackermann
import Proofs.busy_beaver_growth
import Proofs.matrix_quadratic_forms_2
import Proofs.tower_complexity_bounds

namespace bounded_height_framework_2.gaussian_theta_transformations

def bound_with_exponent_two_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, matrix_quadratic_forms_2.product_nk g 2 (matrix_quadratic_forms_2.g_function_bound g) ≤ height_discriminant_degree_bounds.shifted_ackermann 10 g

def linear_bound_by_exponential_10 : Prop :=
  ∀ g : ℕ, matrix_quadratic_forms_2.conductivity_threshold g ≤ height_discriminant_degree_bounds.shifted_ackermann 10 g

def two_var_bound_by_exponential_10 : Prop :=
  ∀ g M : ℕ, matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms g M ≤ height_discriminant_degree_bounds.shifted_ackermann 10 (g + M)

end bounded_height_framework_2.gaussian_theta_transformations
