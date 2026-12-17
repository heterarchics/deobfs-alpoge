import Proofs.ackermann_valuation_bound
import Proofs.transcendence_basis_complexity
import Proofs.mv_poly_partial_derivative
import Proofs.integral_valuation_criterion
import Proofs.commensurability_of_powers
import Proofs.valuation_subring_separation_2
import Proofs.rational_scaling_valuation
import Proofs.distinguished_elements
import Proofs.integral_closure_adjoin
import Proofs.iterated_derivation_valuation
import Proofs.poisson_bracket_derivation
import Proofs.wronskian_independence
import Proofs.bounded_dependence_growth
import Proofs.mv_poly_field_evaluation
import Proofs.valuation_subring_closure
import Proofs.valuation_subring_preservation
import Proofs.resultant_integrality_valuation
import Proofs.valuation_subring_lift
import Proofs.valuation_monomial_integrality
import Proofs.degree_monotonicity_conditions
import Proofs.valuation_norm_height_bound
import Proofs.valuation_scaling_preserve
import Proofs.opaque_lift_field_property
import Proofs.pair_height_valuation
import Proofs.abc_height_lift
import Proofs.height_bound_valuation
import Proofs.lift_preserves_height
import Proofs.derivation_wronskian_bound
import Proofs.polynomial_degree_bounds_3

namespace bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem seq_elem : composite_hypothesis_structure_bivariate_transcendence_valuation :=
  ⟨bit_complexity_bound_alias, valuation_polynomial_factorization_holds, integral_element_in_valuation_ring_main, commensurability_instance, holds_height_bound_valuation_framework,
    nonzero_coord_implies_valuation_subring, trivial_height_bound_valuation_framework, integral_closure_via_monic_poly_result, main_result_59, main_theorem_43,
    derivation_existence_for_independent_tuples_main, degree_transfer_for_shifted_sequence_height_bound_valuation_framework, inductive_step_for_main_existence, seven_hypotheses_prop_chain, main_theorem_height_bound_valuation_framework,
    main_resultant_integrality, lift_preserves_valuation_subring_existence, lift_preserves_property_c_height_bound_valuation_framework_2, trivial_unit_group_transfer_instance, lift_preserves_trivial_unit_group_height_bound_valuation_framework_2,
    conditional_transfer_to_prime_result, opaque_lift_preserves_field_property, main_result_height_bound_valuation_framework_2, lift_preserves_height_property, main_result_height_bound_valuation_framework_3,
    main_theorem_47, lift_product_to_zero_form_result⟩

theorem multinomial_color_sum : equal_sums_powers_main := structure_properties seq_elem

theorem ackermann_17_shifted_height_bound : height_bound_G_variant fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (multinomial_color_sum.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (height_bound_counting_lift.height_bound_growth_estimates.eval_vanishes_monotone (iterated_triple_composition_bounded_by_ackermann_17 g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_triple_composition_bounded_by_ackermann_17 _))
    (add_nonneg zero_le_one (height_bound_counting_lift.height_bound_growth_estimates.discriminant_log_nonneg_valuation_height_bounds_5 F))

theorem ackermann_17_shifted_uniqueness : counting_bound_product_form fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (multinomial_color_sum.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (height_bound_counting_lift.height_bound_growth_estimates.eval_vanishes_monotone (iterated_triple_composition_bounded_by_ackermann_17 g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_triple_composition_bounded_by_ackermann_17 _)) (height_bound_counting_lift.derivation_vanishing_height_bounds.pair_quadratic_form_nonneg P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_triple_composition_bounded_by_ackermann_17 _))
      (add_nonneg zero_le_one (height_bound_counting_lift.height_bound_growth_estimates.discriminant_log_nonneg_valuation_height_bounds_5 F))

theorem ackermann_17_shifted_namespace_property : extended_scheme_height_properties.counting_bound_zero_growth fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F _ _ _ x hx hxb
  refine (multinomial_color_sum.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf h_det_norm_lower_bound F x hx hxb).imp
    (height_bound_counting_lift.height_bound_growth_estimates.eval_vanishes_monotone (iterated_triple_composition_bounded_by_ackermann_17 g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_triple_composition_bounded_by_ackermann_17 _))
    (add_nonneg zero_le_one (height_bound_counting_lift.height_bound_growth_estimates.discriminant_log_nonneg_valuation_height_bounds_5 F))

theorem v_space_satisfies_property : extended_scheme_height_properties.property_v_valuation_ring_extension := extended_scheme_height_properties.height_bound_implies_conclusion_main _ ackermann_17_shifted_namespace_property

end bounded_height_framework.height_bound_valuation_framework
