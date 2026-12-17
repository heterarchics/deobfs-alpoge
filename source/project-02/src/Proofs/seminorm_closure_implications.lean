import Proofs.bounded_poly_representation

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open coefficient_bundle

def seminorm_closure_implies_coprime_interpolation : Prop := seminorm_closure_properties → coprime_interpolation_property

def seminorm_closure_implies_inverse_element : Prop := seminorm_closure_properties → inverse_element_property_integral_covering_and_lifting

def compound_implication_one : Prop := main_structure_prop → seminorm_closure_properties → coprime_interpolation_property → inverse_element_property_integral_covering_and_lifting → exponential_lower_bounds

def size_depth_complexity_upper_bounds : Prop := zero_factorization_log_deriv → hydra_growth_complexity_bounds

def compound_implication_two : Prop := main_structure_prop → exponential_lower_bounds → universal_object_existence_with_universality

def compound_implication_three : Prop := main_structure_prop → seminorm_closure_properties → automorphism_norm_transfer

def compound_implication_four : Prop := main_structure_prop → seminorm_closure_properties → curve_isomorphism_norm_bound

def compound_implication_five : Prop := pair_with_step_bound → coprime_interpolation_property → integral_closure_bounded_characterization

def compound_implication_6_hahn_series_coefficient_bounds_3 : Prop := main_structure_prop → main_representation_property → seminorm_closure_properties → exponential_lower_bounds → hydra_growth_complexity_bounds → bounded_coefficient_extraction → curve_defining_equations_existence

def compound_implication_7 : Prop := main_structure_prop → main_representation_property → seminorm_closure_properties → coprime_interpolation_property → universal_object_existence_with_universality → integral_closure_bounded_characterization →
    curve_defining_polynomials_nonvanishing

def compound_implication_8_hahn_series_coefficient_bounds_2 : Prop := pair_with_step_bound → main_representation_property → seminorm_closure_properties → universal_object_existence_with_universality → automorphism_norm_transfer → curve_isomorphism_norm_bound → curve_extension_with_unique_solutions

def compound_implication_9 : Prop := pair_with_step_bound → curve_defining_equations_existence → curve_defining_polynomials_nonvanishing → curve_extension_with_unique_solutions → existence_of_encoding_system

structure valuation_subring_axioms : Prop where
  main_representation : main_representation_property
  computable_height_bound_3 : seminorm_closure_properties
  h_qexp_compat : seminorm_closure_implies_coprime_interpolation
  seminorm_inv : seminorm_closure_implies_inverse_element
  compound_imp_one : compound_implication_one
  zero : zero_factorization_log_deriv
  iterated_bound_property_holds_growth_bounds_diophantine : size_depth_complexity_upper_bounds
  trunc : bounded_coefficient_extraction
  compound_implication : compound_implication_two
  compound_implication_three_2 : compound_implication_three
  compound_four : compound_implication_four
  compound_implication_five_2 : compound_implication_five
  compound_implication_6 : compound_implication_6_hahn_series_coefficient_bounds_3
  compound_implication_7_2 : compound_implication_7
  compound_implication_2 : compound_implication_8_hahn_series_coefficient_bounds_2
  galois_invariant_subfield : compound_implication_9

theorem valuation_subring_axioms.top (s : valuation_subring_axioms)
    (height_with_iff : main_structure_prop)
    (cells : pair_with_step_bound) : existence_of_encoding_system := by
  have main_representation : main_representation_property := s.main_representation
  have computable_height_bound_3 : seminorm_closure_properties := s.computable_height_bound_3
  have h_qexp_compat : coprime_interpolation_property := s.h_qexp_compat computable_height_bound_3
  have seminorm_inv : inverse_element_property_integral_covering_and_lifting := s.seminorm_inv computable_height_bound_3
  have compound_imp_one : exponential_lower_bounds := s.compound_imp_one
    height_with_iff computable_height_bound_3 h_qexp_compat seminorm_inv
  have zero : zero_factorization_log_deriv := s.zero
  have iterated_bound_property_holds_growth_bounds_diophantine : hydra_growth_complexity_bounds := s.iterated_bound_property_holds_growth_bounds_diophantine zero
  have trunc : bounded_coefficient_extraction := s.trunc
  have compound_implication : universal_object_existence_with_universality := s.compound_implication height_with_iff compound_imp_one
  have compound_implication_three_2 : automorphism_norm_transfer := s.compound_implication_three_2 height_with_iff computable_height_bound_3
  have compound_four : curve_isomorphism_norm_bound := s.compound_four height_with_iff computable_height_bound_3
  have compound_implication_five_2 : integral_closure_bounded_characterization := s.compound_implication_five_2 cells h_qexp_compat
  have compound_implication_6 : curve_defining_equations_existence := s.compound_implication_6
    height_with_iff main_representation computable_height_bound_3 compound_imp_one iterated_bound_property_holds_growth_bounds_diophantine trunc
  have compound_implication_7_2 : curve_defining_polynomials_nonvanishing := s.compound_implication_7_2
    height_with_iff main_representation computable_height_bound_3 h_qexp_compat compound_implication compound_implication_five_2
  have compound_implication_2 : curve_extension_with_unique_solutions := s.compound_implication_2
    cells main_representation computable_height_bound_3 compound_implication compound_implication_three_2 compound_four
  have galois_invariant_subfield : existence_of_encoding_system := s.galois_invariant_subfield
    cells compound_implication_6 compound_implication_7_2 compound_implication_2
  exact galois_invariant_subfield

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
