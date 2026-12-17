module

public import Proofs.boolean_multilinear_witness
import Proofs.boolean_gate_combining
import Proofs.combinatorial_gate_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
variable [Val] {D i x x' w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}
theorem counting_bound_with_upper_estimate (h : gowers_sphere_energy_bounds D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    complex_witness_predicate D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  conditional_gate_encoding.main_complexity_bound_conditional_gate_encoding (conditional_gate_encoding.implies_nonempty h).some hx hs
theorem counting_bound_direct (h : gowers_sphere_energy_bounds D i p x w s) (hs : w ≤ s) :
    multilinear_computation_existence D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  conditional_gate_encoding.main_existence_bound_conditional_gate_encoding (conditional_gate_encoding.implies_nonempty h).some hs

end entropy_decomposition_determinant.circuit_complexity_encoding
