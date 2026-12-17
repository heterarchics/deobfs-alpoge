import Proofs.transcendence_conditions
import Proofs.valuation_integral_separation

set_option autoImplicit false
namespace transcendence_main_conjectures.integral_element_valuation_separation

theorem flat_subproperty_from_valuation_separation : transcendence_main_conjectures.valuation_separation_property_transcendence_main_conjectures := fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ ξ top _ hΔ _ ⟨O, fiber_over_set, hξ, v, nonarchimedean_valuation_sum_bound⟩ => from_avg f.tb ξ top hΔ O fiber_over_set hξ v nonarchimedean_valuation_sum_bound
end transcendence_main_conjectures.integral_element_valuation_separation
