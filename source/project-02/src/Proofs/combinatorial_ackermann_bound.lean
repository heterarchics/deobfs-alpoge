import Proofs.subalgebra_extension_bundle
import Proofs.iterated_ackermann_height_bound

namespace bounded_height_framework.height_bound_conjectures_2

theorem combinatorial_bound_g_le_s (s g : ℕ) (pos : 0 < g) (le : g ≤ s) : derivative_height_conjecture_statement g s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s + 4 * s) :=
  differential_operator_structure.seq_elem.top integral_covering_and_lifting.coefficient_bundle.canonical_chain g s _ _ pos (computability_and_growth_bound_iter22.2 s g pos le)

end bounded_height_framework.height_bound_conjectures_2
