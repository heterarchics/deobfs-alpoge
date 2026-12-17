import Proofs.integral_covering_lift

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

structure main_structure_prop : Prop where
  unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian
  jacobian_groupoid_props : chart_compatibility_under_jacobian
  root : eval_polynomial_at_z
  ring_span_char : ring_span_characterization
  move : phase_map_structure_matrix_quadratic_forms_3
  h_order_valuation : order_valuation
  relation : integral_degree_bound
  pair : Pair
  generate : local_kahler_spanning
  coeff_abs_value_bound : coefficient_absolute_value_bound

structure pair_with_step_bound : Prop where
  height_with_iff : main_structure_prop
  unique_lift_x : unique_lift_property
  poly_char_lifting : polynomial_characterization_integral_covering_and_lifting
  power_sum_newton_identity : jacobian_approximation
  pullback_uniqueness : countability_condition
  normalForm : rigidity_property
  automorphism_ext_field : automorphism_extension_field
  conjugation_mod_ideal_lift : recursive_degree_bounds
  finite_covering_descent_2 : finite_covering_descent
  extensions : dvr_completion_embedding_integral_covering_and_lifting
  model : auxiliary_polynomial_system_height_bound_transcendence
  valuation_subring_contains_local_ring : integral_covering_lifting
  uniform_valuation_bound_valuation_bound_construction : integral_reduction_criterion
  integrally_closed_curve : integrally_closed_curve_properties
  root_valuation_transfer_holds : alg_hom_smoothness
  ideal_integral_closure_2 : ideal_integral_closure
  h_good_reduction_data : existence_of_good_reduction_data
  subalgebra_normalization : number_field_subalgebra_normalization
  integral_point : bounded_coefficient_integral_point

def jacobian_automorphism_implies_chart_compatibility : Prop := unique_automorphism_for_unit_jacobian → chart_compatibility_under_jacobian

def place_lift_to_absolute_value_alias_prop : Prop := unique_automorphism_for_unit_jacobian → chart_compatibility_under_jacobian → eval_polynomial_at_z

def jacobian_chart_implies_chart_ring_properties : Prop := chart_compatibility_under_jacobian → ring_span_characterization

def implication_from_to : Prop := chart_compatibility_under_jacobian → ring_span_characterization → phase_map_structure_matrix_quadratic_forms_3

def chart_ring_implies_bounded_order_subalgebra : Prop := ring_span_characterization → order_valuation

def theorem_yielding_interpolation_condition : Prop := ring_span_characterization → order_valuation → integral_degree_bound

def chart_ring_interpolation_pair_implies_kahler_spanning : Prop := ring_span_characterization → integral_degree_bound → Pair → local_kahler_spanning

def chart_ring_interpolation_growth_implies_coefficient_bound : Prop := ring_span_characterization → integral_degree_bound → coefficient_growth_bound_integral_covering_and_lifting → coefficient_absolute_value_bound

def main_structure_implies_unique_lift : Prop := main_structure_prop → unique_lift_property

def cond_a_implies_b_implies_c : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting

def jacobian_approximation_alias : Prop := main_structure_prop → jacobian_approximation

def cond_a_implies_b_d_e : Prop := main_structure_prop → unique_lift_property → jacobian_approximation → countability_condition

def cond_a_implies_b_f : Prop := main_structure_prop → unique_lift_property → rigidity_property

def cond_a_f_g_jacobian_chart_compatibility_lifting_3 : Prop := main_structure_prop → rigidity_property → automorphism_extension_field

def cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_2 : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting → jacobian_approximation → rigidity_property → recursive_degree_bounds

def cond_a_b_c_e_i_j : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting → countability_condition → nonarchimedean_coefficient_bounds → finite_covering_descent

def field_implication_seven_hypotheses_to : Prop := main_structure_prop → auxiliary_polynomial_system_height_bound_transcendence

def cond_a_b_g_h_i_k_l : Prop := main_structure_prop → unique_lift_property → automorphism_extension_field → recursive_degree_bounds → dvr_completion_embedding_integral_covering_and_lifting → auxiliary_polynomial_system_height_bound_transcendence → integral_covering_lifting

def conclusion_i : Prop := main_structure_prop → normal_form_local

def cond_a_b_g_i_k_m_n : Prop := main_structure_prop → unique_lift_property → automorphism_extension_field → dvr_completion_embedding_integral_covering_and_lifting → auxiliary_polynomial_system_height_bound_transcendence → integral_covering_lifting → normal_form_local → integral_reduction_criterion

def cond_a_implies_o : Prop := main_structure_prop → integrally_closed_curve_properties

def cond_a_implies_p_jacobian_chart_compatibility_lifting_3 : Prop := main_structure_prop → alg_hom_smoothness

def cond_a_implies_q_2 : Prop := main_structure_prop → ideal_integral_closure

def cond_a_p_q_r : Prop := main_structure_prop → alg_hom_smoothness → ideal_integral_closure → existence_of_good_reduction_data

def cond_a_f_g_k_q_s : Prop := main_structure_prop → rigidity_property → automorphism_extension_field → auxiliary_polynomial_system_height_bound_transcendence → ideal_integral_closure → number_field_subalgebra_normalization

def implication_prop : Prop := main_structure_prop → bounded_coefficient_integral_point

structure valuation_subring_axioms : Prop where
  unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian
  jacobian_groupoid_props : jacobian_automorphism_implies_chart_compatibility
  root : place_lift_to_absolute_value_alias_prop
  ring_span_char : jacobian_chart_implies_chart_ring_properties
  move : implication_from_to
  h_order_valuation : chart_ring_implies_bounded_order_subalgebra
  relation : theorem_yielding_interpolation_condition
  pair : Pair
  coeff_growth_bound_2 : coefficient_growth_bound_integral_covering_and_lifting
  generate : chart_ring_interpolation_pair_implies_kahler_spanning
  coeff_abs_value_bound : chart_ring_interpolation_growth_implies_coefficient_bound
  unique_lift_x : main_structure_implies_unique_lift
  poly_char_lifting : cond_a_implies_b_implies_c
  power_sum_newton_identity : jacobian_approximation_alias
  pullback_uniqueness : cond_a_implies_b_d_e
  normalForm : cond_a_implies_b_f
  automorphism_ext_field : cond_a_f_g_jacobian_chart_compatibility_lifting_3
  conjugation_mod_ideal_lift : cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_2
  poly_sub_lift_rel : nonarchimedean_coefficient_bounds
  finite_covering_descent_2 : cond_a_b_c_e_i_j
  extensions : dvr_completion_embedding_integral_covering_and_lifting
  model : field_implication_seven_hypotheses_to
  valuation_subring_contains_local_ring : cond_a_b_g_h_i_k_l
  derivation_existence_weierstrass : conclusion_i
  uniform_valuation_bound_valuation_bound_construction : cond_a_b_g_i_k_m_n
  integrally_closed_curve : cond_a_implies_o
  root_valuation_transfer_holds : cond_a_implies_p_jacobian_chart_compatibility_lifting_3
  ideal_integral_closure_2 : cond_a_implies_q_2
  h_good_reduction_data : cond_a_p_q_r
  subalgebra_normalization : cond_a_f_g_k_q_s
  integral_point : implication_prop

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) : pair_with_step_bound := by
  have unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian := s.unique_aut_unit_jacobian
  have jacobian_groupoid_props : chart_compatibility_under_jacobian := s.jacobian_groupoid_props unique_aut_unit_jacobian
  have root : eval_polynomial_at_z := s.root unique_aut_unit_jacobian jacobian_groupoid_props
  have ring_span_char : ring_span_characterization := s.ring_span_char jacobian_groupoid_props
  have move : phase_map_structure_matrix_quadratic_forms_3 := s.move jacobian_groupoid_props ring_span_char
  have h_order_valuation : order_valuation := s.h_order_valuation ring_span_char
  have relation : integral_degree_bound := s.relation ring_span_char h_order_valuation
  have pair : Pair := s.pair
  have coeff_growth_bound_2 : coefficient_growth_bound_integral_covering_and_lifting := s.coeff_growth_bound_2
  have generate : local_kahler_spanning := s.generate ring_span_char relation pair
  have coeff_abs_value_bound : coefficient_absolute_value_bound := s.coeff_abs_value_bound ring_span_char relation coeff_growth_bound_2
  have height_with_iff : main_structure_prop :=
    ⟨unique_aut_unit_jacobian, jacobian_groupoid_props, root, ring_span_char, move, h_order_valuation, relation, pair, generate, coeff_abs_value_bound⟩
  have unique_lift_x : unique_lift_property := s.unique_lift_x height_with_iff
  have poly_char_lifting : polynomial_characterization_integral_covering_and_lifting := s.poly_char_lifting height_with_iff unique_lift_x
  have power_sum_newton_identity : jacobian_approximation := s.power_sum_newton_identity height_with_iff
  have pullback_uniqueness : countability_condition := s.pullback_uniqueness height_with_iff unique_lift_x power_sum_newton_identity
  have normalForm : rigidity_property := s.normalForm height_with_iff unique_lift_x
  have automorphism_ext_field : automorphism_extension_field := s.automorphism_ext_field height_with_iff normalForm
  have conjugation_mod_ideal_lift : recursive_degree_bounds := s.conjugation_mod_ideal_lift
    height_with_iff unique_lift_x poly_char_lifting power_sum_newton_identity normalForm
  have poly_sub_lift_rel : nonarchimedean_coefficient_bounds := s.poly_sub_lift_rel
  have finite_covering_descent_2 : finite_covering_descent := s.finite_covering_descent_2
    height_with_iff unique_lift_x poly_char_lifting pullback_uniqueness poly_sub_lift_rel
  have extensions : dvr_completion_embedding_integral_covering_and_lifting := s.extensions
  have model : auxiliary_polynomial_system_height_bound_transcendence := s.model height_with_iff
  have valuation_subring_contains_local_ring : integral_covering_lifting := s.valuation_subring_contains_local_ring
    height_with_iff unique_lift_x automorphism_ext_field conjugation_mod_ideal_lift extensions model
  have derivation_existence_weierstrass : normal_form_local := s.derivation_existence_weierstrass height_with_iff
  have uniform_valuation_bound_valuation_bound_construction : integral_reduction_criterion := s.uniform_valuation_bound_valuation_bound_construction
    height_with_iff unique_lift_x automorphism_ext_field extensions model valuation_subring_contains_local_ring derivation_existence_weierstrass
  have integrally_closed_curve : integrally_closed_curve_properties := s.integrally_closed_curve height_with_iff
  have root_valuation_transfer_holds : alg_hom_smoothness := s.root_valuation_transfer_holds height_with_iff
  have ideal_integral_closure_2 : ideal_integral_closure := s.ideal_integral_closure_2 height_with_iff
  have h_good_reduction_data : existence_of_good_reduction_data := s.h_good_reduction_data height_with_iff root_valuation_transfer_holds ideal_integral_closure_2
  have subalgebra_normalization : number_field_subalgebra_normalization := s.subalgebra_normalization
    height_with_iff normalForm automorphism_ext_field model ideal_integral_closure_2
  have integral_point : bounded_coefficient_integral_point := s.integral_point height_with_iff
  have cells : pair_with_step_bound :=
    ⟨height_with_iff, unique_lift_x, poly_char_lifting, power_sum_newton_identity, pullback_uniqueness, normalForm, automorphism_ext_field, conjugation_mod_ideal_lift, finite_covering_descent_2, extensions,
      model, valuation_subring_contains_local_ring, uniform_valuation_bound_valuation_bound_construction, integrally_closed_curve, root_valuation_transfer_holds, ideal_integral_closure_2, h_good_reduction_data, subalgebra_normalization, integral_point⟩
  exact cells

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
