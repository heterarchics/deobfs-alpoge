import Proofs.generator_system_height_bounds
import Proofs.structural_transfer
import Proofs.bounded_height_property
import Proofs.homogeneous_vanishing_chain

namespace abelian_variety_computability

open valuation_height_bounds_4.derivation_height_main bounded_height_framework.V.algebraic_independence_bounding

def transfer_property_one : Prop := power_annihilation → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing →
  ∀ G G', level_relation 1 G G' → main_structural_existence_property G → bounded_height_property_derivation_height_main G → power_decomposition_property G'

def transfer_property_two_abelian_variety_computability_2 : Prop := power_annihilation → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing →
  ∀ G G', level_relation 1 G G' → main_structural_existence_property G → place_sum_height_bound G (shifted_bound_function_algebraic_independence_bounding G) → finite_place_inequality G'

def transfer_property_three : Prop := power_annihilation → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → derivation_condition_holds →
  multivariate_polynomial_bound_prop → ∀ G G', level_relation 1 G G' → main_structural_existence_property G → single_poly_height_bound G (shifted_bound_function_algebraic_independence_bounding G) → homogeneous_polynomial_bound G'

def transfer_property_four : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → derivation_condition_holds →
  multivariate_polynomial_bound_prop → ∀ G G', level_relation 1 G G' → main_structural_existence_property G → multi_poly_height_bound G (shifted_bound_function_algebraic_independence_bounding G) → irreducible_set_polynomial_bound G'

def primitive_element_adjoin : Prop := cone_existence_property_abelian_variety_computability → existence_of_generator_bound_abelian_variety_computability_3

end abelian_variety_computability
