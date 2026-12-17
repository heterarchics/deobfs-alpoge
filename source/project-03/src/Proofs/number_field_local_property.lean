module
public import Proofs.locally_quasi_finite_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open NumberField smooth_frame_approximation_height_bounds

def forall_g_exists_number_field_with_property : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : geometrically_integral_proper_over_spec K) (𝒩 : smooth_model_structure A (𝓞 K)), A.dim = g ∧ locally_quasi_finite_condition 𝒩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
