module
public import Proofs.hasse_derivative_valuation
import Proofs.wronskian_derivations_2
import Proofs.archimedean_consequence
import Proofs.nonarch_val_growth_bound
import Proofs.roth_theorem_assembly_2

namespace bounded_height_framework_2.V.height_bound_roth_theorem

public theorem red_lift_implication_height_bound_roth_theorem : implies_germ_main := fun hC hB hR hL hD hI h_hypothesis_4 hW =>
  germ_final_assembly_height_bound_roth_theorem_3 (germ_existence_from_axioms_height_bound_roth_theorem_3 hC hR hL hD h_hypothesis_4) (germ_archimedean_from_axioms_height_bound_roth_theorem_2 hC hB hR hL hD hI hW)
    (main_result_p_adic_from_axioms hC hB hR hL hD hW)

end bounded_height_framework_2.V.height_bound_roth_theorem
