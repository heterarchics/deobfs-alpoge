import Proofs.irreducibility_framework
import Proofs.derivation_killing_submodule

set_option autoImplicit false

namespace ideal_saturation_main_theorems

theorem implies_main_result_2 : auxiliary_data_spectral_sl2_analytic → fraction_ring_smooth_existence := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := derivation_killing_submodule.triple_from_pair (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, derivation_killing_submodule.fg_implies_finite_span o.sat o.gen o.unit_ratio_nonvanishing o.derivation_axioms_2 o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end ideal_saturation_main_theorems
