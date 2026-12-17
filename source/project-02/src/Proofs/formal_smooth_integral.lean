import Proofs.scheme_smoothness_basic_open
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve

def formally_smooth_at_points : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (extended_scheme_structure_instance : large_curve_properties_bundle) (hint : Integral) (hgen : formally_smooth_at_points) : formal_smoothness_basic_open := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := local_deriv_bound extended_scheme_structure_instance C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
