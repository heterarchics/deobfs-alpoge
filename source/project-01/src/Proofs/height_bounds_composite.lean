import Proofs.presentation_valuation
import Proofs.algebraic_independence_valuation
import Proofs.property_transfer_surjection
import Proofs.auxiliary_poly_construction
import Proofs.approximation_valuation_bounds
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
theorem main_composite_result_height_bounds (matrix_determinant_bound_corollary : main_theorem_transcendence_bounded_freeness_2) (alg : master_axioms) (reg : auxiliary_adjoin_property) (ker : subgroup_is_special) (ht : number_theoretic_transfer) : matrix_bound_from_data :=
  chain_to_matrix_bound_holds_height_bounds (main_result_137 matrix_determinant_bound_corollary alg reg) (gen alg reg ker) holds_height_bounds (helper_prop_in_P ht)
end parametrization_bound_main_framework.P
