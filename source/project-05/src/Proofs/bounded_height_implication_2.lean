import Proofs.bounded_height_extension_2
import Proofs.bounded_height_property
import Proofs.ramification_galois_descent
import Proofs.homogeneous_vanishing_chain
import Proofs.diophantine_parametrization

namespace abelian_variety_computability

open valuation_height_bounds_4.derivation_height_main

def primitive_element_and_adjoin_construction : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → option_eval_and_finiteness →
  ∀ α, bounded_height_property_derivation_height_main α → bounded_height_extension_condition α

namespace torque_structure

def root_existence_number_field : Prop := finite_level_property → power_annihilation → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → divisibility_closure_condition → diophantine_approximation_statement_diophantine_geometry_main_2 →
  option_eval_and_finiteness → ∀ α β, height_bound_main_property α β → bounded_height_extension_with_beta α β

end torque_structure
end abelian_variety_computability
