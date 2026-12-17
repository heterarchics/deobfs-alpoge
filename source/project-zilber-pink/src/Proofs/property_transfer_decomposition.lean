import Proofs.sc_lower_bound_ackermann
import Proofs.self_referential_existence
import Proofs.witt_filtration_decomposition
import Proofs.approximation_data_valuation

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
open almost_complex_lattice_automorphic
variable {F : Sc} {S : zeta_measure_structure}
theorem property_transfer_ackermann_iterate_bounds_2 (h : basis_existence_decomposition.decomposition_conjecture F) : irreducible_triple_structure.orthogonal_decomposition_approximation_hypotheses_valuation_definitions F := fun D R s => let ⟨m, _, E, π, ι, a, b, _⟩ := h D R s; ⟨m, E, π, ι, a, b⟩
end fast_growing_bounds_algebraic.J
