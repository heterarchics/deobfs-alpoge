import Proofs.valuation_subalgebra_property
import Proofs.valuation_integral_criterion
set_option autoImplicit false
namespace ideal_saturation_main_theorems.G

theorem extended_hypothesis_implies_integral_membership : extended_hypothesis_structure → integral_element_membership_valuation_subalgebra_implications := fun _ _ _ _ _ _ _ B _ O y dom hermitian_norm hy H => valuation_integrality.fin B O y dom hermitian_norm hy H

end ideal_saturation_main_theorems.G
