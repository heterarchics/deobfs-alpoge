module
public import Proofs.linear_growth_height_bound
public import Proofs.growth_function_height_bound
public import Proofs.polynomial_height_finiteness_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift

theorem conditional_consequences_of_existence_holds : polynomial_height_finiteness := fun hF G =>
  ⟨polynomial_height_finiteness.pointwise_linear_growth_bound_from_height_variant hF G, fun _ => polynomial_height_finiteness.height_bound_with_growth_function_polynomial_height_finiteness hF G,
    polynomial_height_finiteness.under_conditions_polynomial_height_finiteness hF G⟩

end bounded_height_framework.height_bound_counting_lift
