import Proofs.derivation_filtration
import Proofs.valuation_transcendence_replacement
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement

theorem denominator_clearing_property_valuation_bound_transcendence_basis_replacement (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (adjugate_times_eval : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : derivation_approximation_framework.denominator_clearing_property_derivation_approximation_framework := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => auxiliary_denominator_existence main_result_6_2 adjugate_times_eval f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
