module
public import Proofs.kaehler_differential_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds

def dual_galois_property : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : proper_integral_group_scheme K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : proper_integral_group_scheme L) (ψ : A.function_field_adjoin →+* A'.function_field_adjoin) (𝒩 : smooth_model_structure A' (𝓞 L)),
      commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ ∧ IsProper 𝒩.hom

end bounded_height_framework_2.gaussian_theta_transformations.Dual
