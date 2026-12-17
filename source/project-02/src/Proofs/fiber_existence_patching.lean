import Proofs.nodal_family_adele_norms

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open AlgebraicGeometry NumberField

def high_dimensional_fiber_existence : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus_2 ∧ patching_data_valuation_ring_core C f i

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
