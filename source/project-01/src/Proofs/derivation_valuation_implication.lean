import Proofs.k_data_frame_bundle
import Proofs.valuation_extension_construction

set_option autoImplicit false
namespace ideal_saturation_main_theorems.K
theorem implies_from_derivation_valuation_framework : k_data_bundle_structure → valuation_extension_with_triviality := fun o Ω _ _ _ _ _ _ _ _ _ _ _ _ _ y μ _ tb G_composition _ open_ball sc_iterate_predicate =>
  ⟨valuation_extension_construction_2.nonunit_iff_has_zero Ω y μ, valuation_extension_construction_2.main_result o.valuation_bounded_approximation_from_factorization o.main_result_6_2 o.div_valuation_eq_one o.valuation_extension_property_instance o.height_function_diameter_properties_from_analyticity o.differential_ideal_condition_holds_algebraic_independence_transfer_4 tb G_composition open_ball.2.1 sc_iterate_predicate, valuation_extension_construction_2.valuation_extension_agrees_with_base open_ball.2.1, fun _ _ _ _ _ _ h => if_pos h⟩
end ideal_saturation_main_theorems.K
