import Proofs.spectral_operator_sl2
import Proofs.operator_completion_approximation
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem approximation_convergence_property_holds : approximation_convergence_prop := fun _ _ _ X J J' hX left_kernel_of_one_minus_eps ⟨_, box_power⟩ t box_scalar_multiple ⟨_, card_le_two_pow_threshold⟩ u p =>
  etale_lifting.unit_graph_submodule X u (etale_lifting.adjoint_orthogonality_implication X J J' hX left_kernel_of_one_minus_eps box_power t box_scalar_multiple card_le_two_pow_threshold u p)

end ideal_saturation_main_theorems.spectral_sl2_analytic
