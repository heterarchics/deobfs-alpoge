import Proofs.cyclotomic_galois_action
import Proofs.norm_preserving_subgroup

namespace axiom_bundle.grid_pair

open NumberField galois_stabilizer_arithmetic
variable {K : field_structure_def} [NumberField K] {w : rule_entry K}

theorem frobenius_fixed_point_root_unity (E : padic_data w) {N : ℕ} (hw : ¬ derivation_structure_standard_etale_charts w N) {g : stabilizer_of_intermediate_field K} (hg : E.valuation_ring_contraction g) {z : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using cyclotomic_galois_action_on_roots E hw hg hz

end axiom_bundle.grid_pair
