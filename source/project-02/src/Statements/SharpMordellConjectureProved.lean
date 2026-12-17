import Statements.SharpMordellConjectureDefinitions
import Proofs.ackermann_height_bound_3
import Proofs.ackermann_growth_bound
import Proofs.iterated_ackermann_height_bound
import Proofs.uniform_height_bound_9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace sharp_mordell_conjecture

theorem T_r_determine_point : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_19_shifted_bounded_height_approximation) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_19_shifted_height_bound_with_error)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_function_uniqueness_instance) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_asymptotic_bound_field_extension_valuation_2) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.finite_bad_locus_property_field_extension_valuation_2)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.is_adic_complete_span_p) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_comparison_between_forms_instance) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_predicate_implication_instance) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_at_ackermann_24)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.uniform_bound_property_field_extension_valuation_3) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_at_iterated_ackermann_24) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.exact_height_shift_field_extension_valuation_3) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.is_glb_pair_bound)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.ack_bound_field_extension_valuation_3) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.ack_bound_field_extension_valuation_2) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_ackermann_bounds_iff) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.canonical_ackermann_bounds_iff_milnor_wood_equivalences) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.divisor_ackermann_bounds_iff_milnor_wood_equivalences)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.additive_error_bound_main) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.base_case_approximation_main) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.bounded_approximation_conjecture_main)) ∧
    ((type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_under_condition_field_extension_valuation) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.divisor_forms_iff) ∧
      (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.pair_swap_equiv)) ∧
    ((type_of% @_root_.bounded_height_framework.height_bound_conjectures_2.computability_and_growth_bound_iter22) ∧
      (type_of% @_root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_computable_holds))) :=
  and_congr milnor_wood_equivalences.explicit_inequalities_iff
    (and_congr milnor_wood_equivalences.sharp_inequality_iff_three_conditions
    (and_congr milnor_wood_equivalences.comparisons_iff_four_conditions
    (and_congr milnor_wood_equivalences.explicit_constants_form_iff_conditions
    (and_congr milnor_wood_equivalences.ackermann_bounds_iff_five_conditions
    (and_congr milnor_wood_equivalences.auxiliary_inequalities_iff_three_conditions
    (and_congr milnor_wood_equivalences.families_iff_conditions
    milnor_wood_equivalences.rings_iff_two_conditions))))))

theorem t_maps_to_aeval : SharpMordellConjecture.Statement :=
  T_r_determine_point.mpr ⟨⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_19_shifted_bounded_height_approximation, @_root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_19_shifted_height_bound_with_error⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.height_function_uniqueness_instance, @_root_.bounded_height_framework.smooth_proper_integral_curve.height_asymptotic_bound_field_extension_valuation_2, @_root_.bounded_height_framework.smooth_proper_integral_curve.finite_bad_locus_property_field_extension_valuation_2⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.is_adic_complete_span_p, @_root_.bounded_height_framework.smooth_proper_integral_curve.height_comparison_between_forms_instance, @_root_.bounded_height_framework.smooth_proper_integral_curve.height_predicate_implication_instance, @_root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_at_ackermann_24⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.uniform_bound_property_field_extension_valuation_3, @_root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_at_iterated_ackermann_24, @_root_.bounded_height_framework.smooth_proper_integral_curve.exact_height_shift_field_extension_valuation_3, @_root_.bounded_height_framework.smooth_proper_integral_curve.is_glb_pair_bound⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.ack_bound_field_extension_valuation_3, @_root_.bounded_height_framework.smooth_proper_integral_curve.ack_bound_field_extension_valuation_2, @_root_.bounded_height_framework.smooth_proper_integral_curve.height_ackermann_bounds_iff, @_root_.bounded_height_framework.smooth_proper_integral_curve.canonical_ackermann_bounds_iff_milnor_wood_equivalences, @_root_.bounded_height_framework.smooth_proper_integral_curve.divisor_ackermann_bounds_iff_milnor_wood_equivalences⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.additive_error_bound_main, @_root_.bounded_height_framework.smooth_proper_integral_curve.base_case_approximation_main, @_root_.bounded_height_framework.smooth_proper_integral_curve.bounded_approximation_conjecture_main⟩,
    ⟨@_root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_under_condition_field_extension_valuation, @_root_.bounded_height_framework.smooth_proper_integral_curve.divisor_forms_iff, @_root_.bounded_height_framework.smooth_proper_integral_curve.pair_swap_equiv⟩,
    ⟨@_root_.bounded_height_framework.height_bound_conjectures_2.computability_and_growth_bound_iter22, @_root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_computable_holds⟩⟩

end sharp_mordell_conjecture
