import Proofs.curve_height_bound_family
import Proofs.derivation_existence_flat
import Proofs.formally_smooth_pullback
import Proofs.formally_smooth_reduced

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

open smoothness_criterion_derivations in
theorem smoothness_criterion_derivations (k : main_prop_structure) (hN : derivation_existence_conjecture) (hypothesis_h : scheme_point_ideal_equivalence) : pullback_proper_flat_smooth_char := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, witt_span_set f h4, torsor_construction k h1 h4⟩⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
