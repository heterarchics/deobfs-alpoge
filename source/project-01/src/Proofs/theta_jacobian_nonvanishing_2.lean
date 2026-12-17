module
public import Proofs.theta_jacobian_derivatives

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem jacobian_nonvanishing_from_theta_derivatives (h : theta_derivatives_linearly_independent) (hO : implication_theta_derivatives_to_jacobian) :
    jacobian_nonvanishing :=
  hO h

theorem theta_zero_locus_implies_polynomial_span_gaussian_theta_transformations_3 (h : theta_zero_locus_is_line) (hO : implication_theta_zero_locus_to_polynomial_span) :
    polynomial_span_of_ideal_vanishing :=
  hO h

theorem theta_derivative_independence_implies_jacobian_nonvanishing_gaussian_theta_transformations_3 (h : theta_derivative_linear_independence_gaussian_theta_transformations) (hO : implication_theta_derivative_independence_to_jacobian) :
    jacobian_nonvanishing :=
  hO h

end bounded_height_framework_2.gaussian_theta_transformations
