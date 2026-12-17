import Proofs.good_valuation_transfer
import Proofs.valuation_growth_bounds

set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
theorem implication_to_ambient_hypotheses_valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_integral_family_bilinear_form_shift_operator := fun _ _ _ _ _ _ _ _ _ _ _ y f g H => ratio_bound_step.from_avg y f g H
end ideal_saturation_main_theorems.B
