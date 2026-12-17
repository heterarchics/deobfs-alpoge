import Proofs.integral_covering_lift

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.jacobian_chart_compatibility_lifting

structure main_structure_prop : Prop where
  unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian
  jacobian_groupoid_props : chart_compatibility_under_jacobian
  root : sqrt_expression_vanishing
  ring_span_char : ring_span_characterization
  move : sum_elimination_family_construction
  h_order_valuation : order_valuation
  relation : integral_degree_bound
  pair : Pair
  generate : subalgebra_integrality_propagation
  coeff_abs_value_bound : coefficient_absolute_value_bound

structure pair_with_step_bound : Prop where
  evaluation_sum_endomorphism : main_structure_prop
  unique_lift_x : unique_lift_property
  poly_char_lifting : polynomial_characterization_integral_covering_and_lifting
  coeff_val_strict_bound : jacobian_approximation
  nsmul_kernel_card_eq : boundedness_uniqueness
  normalForm : rigidity_property
  automorphism_ext_field : automorphism_extension_field
  conjugation_mod_ideal_lift : recursive_degree_bounds
  finite_covering_descent_2 : finite_covering_descent
  extensions : dvr_completion_embedding_integral_covering_and_lifting
  model : presentation_data_descent_data_frobenius_lifting
  valuation_subring_contains_local_ring : valuation_bound_def
  uniform_valuation_bound_valuation_bound_construction : integral_reduction_criterion
  integrally_closed_curve : integrally_closed_curve_properties
  root_valuation_transfer_holds : alg_hom_smoothness
  ideal_integral_closure_2 : ideal_integral_closure
  h_good_reduction_data : existence_of_good_reduction_data
  subalgebra_normalization : number_field_subalgebra_normalization
  integral_point : bounded_coefficient_integral_point

def jacobian_automorphism_implies_chart_compatibility : Prop := unique_automorphism_for_unit_jacobian → chart_compatibility_under_jacobian

def jacobian_chart_implies_valuation_decomposition : Prop := unique_automorphism_for_unit_jacobian → chart_compatibility_under_jacobian → sqrt_expression_vanishing

def jacobian_chart_implies_chart_ring_properties : Prop := chart_compatibility_under_jacobian → ring_span_characterization

def jacobian_chart_and_ring_implies_move_condition : Prop := chart_compatibility_under_jacobian → ring_span_characterization → sum_elimination_family_construction

def chart_ring_implies_bounded_order_subalgebra : Prop := ring_span_characterization → order_valuation

def chart_ring_and_subalgebra_implies_interpolation : Prop := ring_span_characterization → order_valuation → integral_degree_bound

def chart_ring_interpolation_pair_implies_kahler_spanning : Prop := ring_span_characterization → integral_degree_bound → Pair → subalgebra_integrality_propagation

def chart_ring_interpolation_growth_implies_coefficient_bound : Prop := ring_span_characterization → integral_degree_bound → coefficient_growth_bound_integral_covering_and_lifting → coefficient_absolute_value_bound

def main_structure_implies_unique_lift : Prop := main_structure_prop → unique_lift_property

def cond_a_implies_b_implies_c : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting

def cond_a_implies_d_jacobian_chart_compatibility_lifting : Prop := main_structure_prop → jacobian_approximation

def cond_a_implies_b_d_e : Prop := main_structure_prop → unique_lift_property → jacobian_approximation → boundedness_uniqueness

def cond_a_implies_b_f : Prop := main_structure_prop → unique_lift_property → rigidity_property

def cond_a_f_g_jacobian_chart_compatibility_lifting_3 : Prop := main_structure_prop → rigidity_property → automorphism_extension_field

def cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_2 : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting → jacobian_approximation → rigidity_property → recursive_degree_bounds

def cond_a_b_c_e_i_j : Prop := main_structure_prop → unique_lift_property → polynomial_characterization_integral_covering_and_lifting → boundedness_uniqueness → nonarchimedean_coefficient_bounds → finite_covering_descent

def cond_a_implies_k_jacobian_chart_compatibility_lifting : Prop := main_structure_prop → presentation_data_descent_data_frobenius_lifting

def cond_a_b_g_h_i_k_l : Prop := main_structure_prop → unique_lift_property → automorphism_extension_field → recursive_degree_bounds → dvr_completion_embedding_integral_covering_and_lifting → presentation_data_descent_data_frobenius_lifting → valuation_bound_def

def conclusion_i : Prop := main_structure_prop → normal_form_local

def cond_a_b_g_i_k_m_n : Prop := main_structure_prop → unique_lift_property → automorphism_extension_field → dvr_completion_embedding_integral_covering_and_lifting → presentation_data_descent_data_frobenius_lifting → valuation_bound_def → normal_form_local → integral_reduction_criterion

def cond_a_implies_o : Prop := main_structure_prop → integrally_closed_curve_properties

def cond_a_implies_p_jacobian_chart_compatibility_lifting_3 : Prop := main_structure_prop → alg_hom_smoothness

def cond_a_implies_q : Prop := main_structure_prop → ideal_integral_closure

def cond_a_p_q_r : Prop := main_structure_prop → alg_hom_smoothness → ideal_integral_closure → existence_of_good_reduction_data

def cond_a_f_g_k_q_s : Prop := main_structure_prop → rigidity_property → automorphism_extension_field → presentation_data_descent_data_frobenius_lifting → ideal_integral_closure → number_field_subalgebra_normalization

def implication_prop : Prop := main_structure_prop → bounded_coefficient_integral_point

structure conjunction_bundle_main_implication_framework : Prop where
  unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian
  jacobian_groupoid_props : jacobian_automorphism_implies_chart_compatibility
  root : jacobian_chart_implies_valuation_decomposition
  ring_span_char : jacobian_chart_implies_chart_ring_properties
  move : jacobian_chart_and_ring_implies_move_condition
  h_order_valuation : chart_ring_implies_bounded_order_subalgebra
  relation : chart_ring_and_subalgebra_implies_interpolation
  pair : Pair
  coeff_growth_bound : coefficient_growth_bound_integral_covering_and_lifting
  generate : chart_ring_interpolation_pair_implies_kahler_spanning
  coeff_abs_value_bound : chart_ring_interpolation_growth_implies_coefficient_bound
  unique_lift_x : main_structure_implies_unique_lift
  poly_char_lifting : cond_a_implies_b_implies_c
  coeff_val_strict_bound : cond_a_implies_d_jacobian_chart_compatibility_lifting
  nsmul_kernel_card_eq : cond_a_implies_b_d_e
  normalForm : cond_a_implies_b_f
  automorphism_ext_field : cond_a_f_g_jacobian_chart_compatibility_lifting_3
  conjugation_mod_ideal_lift : cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_2
  poly_sub_lift_rel : nonarchimedean_coefficient_bounds
  finite_covering_descent_2 : cond_a_b_c_e_i_j
  extensions : dvr_completion_embedding_integral_covering_and_lifting
  model : cond_a_implies_k_jacobian_chart_compatibility_lifting
  valuation_subring_contains_local_ring : cond_a_b_g_h_i_k_l
  construct_lattice_data : conclusion_i
  uniform_valuation_bound_valuation_bound_construction : cond_a_b_g_i_k_m_n
  integrally_closed_curve : cond_a_implies_o
  root_valuation_transfer_holds : cond_a_implies_p_jacobian_chart_compatibility_lifting_3
  ideal_integral_closure_2 : cond_a_implies_q
  h_good_reduction_data : cond_a_p_q_r
  subalgebra_normalization : cond_a_f_g_k_q_s
  integral_point : implication_prop

theorem conjunction_bundle_main_implication_framework.top (s : conjunction_bundle_main_implication_framework) : pair_with_step_bound := by
  have unique_aut_unit_jacobian : unique_automorphism_for_unit_jacobian := s.unique_aut_unit_jacobian
  have jacobian_groupoid_props : chart_compatibility_under_jacobian := s.jacobian_groupoid_props unique_aut_unit_jacobian
  have root : sqrt_expression_vanishing := s.root unique_aut_unit_jacobian jacobian_groupoid_props
  have ring_span_char : ring_span_characterization := s.ring_span_char jacobian_groupoid_props
  have move : sum_elimination_family_construction := s.move jacobian_groupoid_props ring_span_char
  have h_order_valuation : order_valuation := s.h_order_valuation ring_span_char
  have relation : integral_degree_bound := s.relation ring_span_char h_order_valuation
  have pair : Pair := s.pair
  have coeff_growth_bound : coefficient_growth_bound_integral_covering_and_lifting := s.coeff_growth_bound
  have generate : subalgebra_integrality_propagation := s.generate ring_span_char relation pair
  have coeff_abs_value_bound : coefficient_absolute_value_bound := s.coeff_abs_value_bound ring_span_char relation coeff_growth_bound
  have evaluation_sum_endomorphism : main_structure_prop :=
    ⟨unique_aut_unit_jacobian, jacobian_groupoid_props, root, ring_span_char, move, h_order_valuation, relation, pair, generate, coeff_abs_value_bound⟩
  have unique_lift_x : unique_lift_property := s.unique_lift_x evaluation_sum_endomorphism
  have poly_char_lifting : polynomial_characterization_integral_covering_and_lifting := s.poly_char_lifting evaluation_sum_endomorphism unique_lift_x
  have coeff_val_strict_bound : jacobian_approximation := s.coeff_val_strict_bound evaluation_sum_endomorphism
  have nsmul_kernel_card_eq : boundedness_uniqueness := s.nsmul_kernel_card_eq evaluation_sum_endomorphism unique_lift_x coeff_val_strict_bound
  have normalForm : rigidity_property := s.normalForm evaluation_sum_endomorphism unique_lift_x
  have automorphism_ext_field : automorphism_extension_field := s.automorphism_ext_field evaluation_sum_endomorphism normalForm
  have conjugation_mod_ideal_lift : recursive_degree_bounds := s.conjugation_mod_ideal_lift
    evaluation_sum_endomorphism unique_lift_x poly_char_lifting coeff_val_strict_bound normalForm
  have poly_sub_lift_rel : nonarchimedean_coefficient_bounds := s.poly_sub_lift_rel
  have finite_covering_descent_2 : finite_covering_descent := s.finite_covering_descent_2
    evaluation_sum_endomorphism unique_lift_x poly_char_lifting nsmul_kernel_card_eq poly_sub_lift_rel
  have extensions : dvr_completion_embedding_integral_covering_and_lifting := s.extensions
  have model : presentation_data_descent_data_frobenius_lifting := s.model evaluation_sum_endomorphism
  have valuation_subring_contains_local_ring : valuation_bound_def := s.valuation_subring_contains_local_ring
    evaluation_sum_endomorphism unique_lift_x automorphism_ext_field conjugation_mod_ideal_lift extensions model
  have construct_lattice_data : normal_form_local := s.construct_lattice_data evaluation_sum_endomorphism
  have uniform_valuation_bound_valuation_bound_construction : integral_reduction_criterion := s.uniform_valuation_bound_valuation_bound_construction
    evaluation_sum_endomorphism unique_lift_x automorphism_ext_field extensions model valuation_subring_contains_local_ring construct_lattice_data
  have integrally_closed_curve : integrally_closed_curve_properties := s.integrally_closed_curve evaluation_sum_endomorphism
  have root_valuation_transfer_holds : alg_hom_smoothness := s.root_valuation_transfer_holds evaluation_sum_endomorphism
  have ideal_integral_closure_2 : ideal_integral_closure := s.ideal_integral_closure_2 evaluation_sum_endomorphism
  have h_good_reduction_data : existence_of_good_reduction_data := s.h_good_reduction_data evaluation_sum_endomorphism root_valuation_transfer_holds ideal_integral_closure_2
  have subalgebra_normalization : number_field_subalgebra_normalization := s.subalgebra_normalization
    evaluation_sum_endomorphism normalForm automorphism_ext_field model ideal_integral_closure_2
  have integral_point : bounded_coefficient_integral_point := s.integral_point evaluation_sum_endomorphism
  have cells : pair_with_step_bound :=
    ⟨evaluation_sum_endomorphism, unique_lift_x, poly_char_lifting, coeff_val_strict_bound, nsmul_kernel_card_eq, normalForm, automorphism_ext_field, conjugation_mod_ideal_lift, finite_covering_descent_2, extensions,
      model, valuation_subring_contains_local_ring, uniform_valuation_bound_valuation_bound_construction, integrally_closed_curve, root_valuation_transfer_holds, ideal_integral_closure_2, h_good_reduction_data, subalgebra_normalization, integral_point⟩
  exact cells

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.jacobian_chart_compatibility_lifting
