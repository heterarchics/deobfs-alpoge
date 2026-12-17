module
public import Proofs.theta_function_analyticity
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

def implication_theta_derivatives_to_jacobian : Prop :=
  theta_derivatives_linearly_independent → jacobian_nonvanishing

def implication_theta_zero_locus_to_polynomial_span : Prop :=
  theta_zero_locus_is_line → polynomial_span_of_ideal_vanishing

def implication_theta_derivative_independence_to_jacobian : Prop :=
  theta_derivative_linear_independence_gaussian_theta_transformations → jacobian_nonvanishing

end bounded_height_framework_2.gaussian_theta_transformations
