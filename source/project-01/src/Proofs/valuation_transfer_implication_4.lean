import Proofs.good_valuation_transfer
import Proofs.lifted_relations_transfer

namespace ideal_saturation_main_theorems.B

theorem implication_b_to_c_ambient_hypotheses_valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → uniform_specialization_over_algebraically_closed :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom h ht hχ => iterate_growth_properties.from_avg hom h ht hχ

end ideal_saturation_main_theorems.B
