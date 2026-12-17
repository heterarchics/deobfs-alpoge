import Proofs.equiv_polynomial_axioms
import Proofs.jacobian_trace_integral

set_option autoImplicit false
noncomputable section

namespace ideal_saturation_main_theorems.E

theorem conjunction_implies_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → integrality_with_independent_variables := by
  intro _ _ N c k L _ _ _ _ ξ κ G σ ht hG hi h2 hw
  exact axiomatization_bundle.from_avg ξ κ G σ _ ht hG hi (Set.image_eq_range ξ _) h2 hw

end ideal_saturation_main_theorems.E
