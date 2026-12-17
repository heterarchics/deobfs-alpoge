import Proofs.flat_structure_bounds
import Proofs.degree_lt_ideal
import Proofs.divisibility_ideal_property
import Proofs.trace_dual_basis_2
import Proofs.jacobi_zariski_map
import Proofs.flatness_system_instance
import Proofs.house_weight_log_bounds
import Proofs.ideal_factorization_bound
import Proofs.flat_condition_b
import Proofs.flat_condition_theorem
import Proofs.flat_condition_implication
import Proofs.ghost_witt_vector_complex
import Proofs.witt_poly_evaluation
import Proofs.flat_instance_condition

namespace bounded_height_framework.Flat
open bounded_height_framework.algebraic_number_theory_minkowski

theorem flat_ring_instance : flat_structure_flatness_system_polynomials_and_solution_existence where
  ring := m_divisibility_ideal_property_holds
  h_col_matrix_zero := different_ideal_kahler_vanishing
  conductor := main_ideal_surjectivity_theorem
  derivative_of_minimal_polynomial := main_result_51
  element := flat_instance_flatness_system_polynomials_and_solution_existence_2
  arch := house_is_admissible_weight
  place := flat_condition_instance
  auxiliary_polynomial_pair := flat_condition_b_holds
  flat_condition_c_2 := flat_condition_theorem
  values := flat_condition_d_holds
  identity := flat_instance_flatness_system_polynomials_and_solution_existence_3
  map_stab := flat_module_main
  formula := flat_instance_satisfies_condition

end bounded_height_framework.Flat
