import Proofs.valuation_subalgebra_property
import Proofs.derivation_valuation_bound_5
set_option autoImplicit false
namespace ideal_saturation_main_theorems.G

theorem extended_hypothesis_implies_valuation_inequality : extended_hypothesis_structure → valuation_strict_inequality_two_elements := fun o _ _ _ _ _ _ O z w u D f adjugate_times_eval un hu =>
  zero_counting_open_domain.from_avg o.main_result_6_2 o.shift_deriv O z w u D f adjugate_times_eval un hu

end ideal_saturation_main_theorems.G
