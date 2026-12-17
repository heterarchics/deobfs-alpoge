import Proofs.valuation_lifting_main
import Proofs.monotone_valuation_implication

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.rational_cast_linear_maps
def uniform_growth_bound : Prop := Nonempty zeta_measure_structure
def holds_free_lattice_evaluation : Prop := (∀ S, matrix_degree_bounded.is_valid_section S) ∧ (∀ S, matrix_degree_bounded.global_system_existence S) ∧ (∀ S, matrix_degree_bounded.valuation_power_of_prime S) ∧ (∀ S, lie_adjugation_intertwining.existence_of_c_n S)
end almost_complex_lattice_automorphic.rational_cast_linear_maps
