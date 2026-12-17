module
public import Proofs.local_embedding_approximation_2
public import Proofs.galois_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc

def local_prop : Prop := local_factorization_property_local_embedding_approximation_2 → step_case

def witt_filtration_predicates : Prop :=
  bounded_height_framework.V.abelian_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → bounded_height_framework.V.abelian_data.teichmuller_lift_bound_witt_vector_valuation_filtration_2 → bounded_height_framework.V.abelian_data.teichmuller_unit_filtration → schmidt_subspace_property → filtration_product_bound_local_embedding_approximation → main_local_existence

def galois_interpolation_implies_selective_vanishing : Prop := galois_interpolation → selective_vanishing_polynomial

def galois_main_implication_chain : Prop := galois_interpolation → basis_element_not_in_span → galois_integral_element_existence → step_condition → ramification_height → subgroup_polynomial_coefficient_valuation → interpolation_polynomial_existence_local_embedding_approximation

def coefficient_valuation_implies_simultaneous_approximation : Prop := coeff_valuation_lower_bound → coeff_valuation_implies_valuation → simultaneous_approximation_polynomial

def loc_prop_b : Prop :=
  valuation_padic_agreement → galois_interpolation → coeff_valuation_lower_bound → coeff_valuation_implies_valuation → step_condition → interpolation_polynomial_existence_local_embedding_approximation → selective_vanishing_polynomial → simultaneous_approximation_polynomial → p_adic_solution_existence

def loc_prop_c : Prop := galois_interpolation → complex_approximation_polynomial → archimedean_solution_existence

def loc_prop_d : Prop := integral_clearing_denominator_local_embedding_approximation → inverse_integral_element_bound → integral_scaling_implies_valuation_local_embedding_approximation → approximation_condition_weighted_triple_approximation

def loc_prop_e : Prop := main_local_existence → bounded_height_framework.V.abelian_data.hensel_lift_witt_vectors → evaluation_identity_statement

def loc_prop_f : Prop := approximation_condition_weighted_triple_approximation → p_adic_solution_existence → is_admissible_log_weight → valuation_padic_agreement → nonarchimedean_frame_element_bound

def loc_prop_g : Prop := approximation_condition_weighted_triple_approximation → archimedean_solution_existence → archimedean_approximation_statement

def loc_prop_h : Prop := step_case → evaluation_identity_statement → nonarchimedean_frame_element_bound → archimedean_approximation_statement → global_witt_condition → polynomial_height_growth_bound → bounded_height_framework.height_bound_implications.Core.core_existence_implies_galois_main

end bounded_height_framework.height_bound_implications.Loc
