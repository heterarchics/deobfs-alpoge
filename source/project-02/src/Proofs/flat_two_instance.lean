import Proofs.flat_structure_bounds
import Proofs.kahler_differential_vanishing
import Proofs.kahler_differential_ideal
import Proofs.witt_polynomial_identities
import Proofs.polynomial_truncation
import Proofs.homogeneous_polynomial_swap
import Proofs.weight_submodule_witt
import Proofs.witt_vector_coefficients_5
import Proofs.flat_weight_degree
import Proofs.different_radical_bound
import Proofs.flat_parameter_existence
import Proofs.ideal_approx_congruence
import Proofs.flat_spectrum_chain
import Proofs.place_height_discriminant_bounds
import Proofs.valuation_norm_decomposition
import Proofs.flat_instance_main
import Proofs.flat_degree_bounds

namespace bounded_height_framework.Flat.paired_orthogonality
open bounded_height_framework.algebraic_number_theory_minkowski

theorem seq_elem : valuation_subring_axioms where
  two := kahler_zero_implies_two_div_main
  loc := kahler_vanishing_local_approximation
  second := witt_vector_polynomials_instance
  pair_to_index := homogeneity_implies_coprimality_main
  transfer_structure_instance_solution_search_encoding := trivial_placeholder_prop_i
  mono := flat_main_theorem_flat_main_constructions
  step := homogeneity_implies_witt_ideal_flat_main_constructions_3
  triple_from_pair := flat_main_theorem_wrapper
  base := bounded_approximation_to_existence
  choice := main_result_248
  theorem_b_approximate_element_in_ideal := flat_approximation_implies_height_bound
  finite := flat_prop_chain_implication
  infinite := flat_prop_chain_main_result
  tensor_add_subgroup_closure := flat_height_summation_holds
  cover := flat_one_instance
  slope := flat_section_computability_result

end bounded_height_framework.Flat.paired_orthogonality
