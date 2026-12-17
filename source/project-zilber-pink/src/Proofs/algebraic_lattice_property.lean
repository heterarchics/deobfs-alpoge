import Proofs.invertible_pair_descends
import Proofs.bounded_field_degree_2
import Proofs.arithmetic_function_properties
import Proofs.bounded_coefficient_decomposition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {g g' s s' : sq_matrix n R} {w w' : integer_vector_equiv l}
theorem is_algebraic_group_decomposition : integral_lattice_basis_property :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_existence_with_order eventual_algebraicity_holds (fast_growing_bounds_algebraic.algebraic_group_decomposition.multilinear_component_sum fast_growing_bounds_algebraic.bounded_field_degree_framework.x_9_is_monotone).aut
end almost_complex_lattice_automorphic.algebraic_group_decomposition
