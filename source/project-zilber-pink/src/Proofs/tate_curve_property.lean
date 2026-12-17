import Proofs.spectral_property_finiteness
import Proofs.matrix_cover_decomp

set_option autoImplicit false

namespace good_triples_height.G
open theta_series_lie_algebra

theorem orbit_closure_of_point_orbit_is_arithmetic (al : spectral_and_dimension_conditions 9) (sz : ∀ g M r 𝔲 (D : cell_lifting_data g r M 𝔲) R, OpSubgroupStructure 9 g M → size_bound_condition_good_triples_height g r M R →
    D.bound_predicate (extended_siegel_domain g r) (approximation_growth_bounds.E 9 R)) : tate_curve_property := fun g M l =>
  ⟨l.product_with_multiplier, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end good_triples_height.G
