import Proofs.kaehler_differential_forms

namespace bounded_height_framework.gaussian_theta_transformations.main_implication_framework
open AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds

def number_field_ring_integer_existence : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : geometrically_integral_proper_over_spec K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : geometrically_integral_proper_over_spec L) (ψ : A.functionField_abelian_scheme_morphisms →+* A'.functionField_abelian_scheme_morphisms) (𝒩 : smooth_model_structure A' (𝓞 L)),
      commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.unique_extension_property_neron_model_extension_sets

end bounded_height_framework.gaussian_theta_transformations.main_implication_framework
