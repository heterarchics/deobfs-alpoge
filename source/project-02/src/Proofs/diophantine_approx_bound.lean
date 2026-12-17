module

public import Proofs.boolean_multilinear_witness
import Proofs.boolean_gate_degree_bound
import Proofs.conditional_gate_polynomials

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
variable [Val] {D i x x' w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}
theorem diophantine_approximation_weakening (h : gowers_sphere_energy_bounds D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    complex_witness_predicate D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (conditional_gate_encoding.existence_implies_nonempty h).elim fun S => conditional_gate_encoding.main_bound_theorem_conditional_gate_encoding S hx hs
theorem diophantine_approximation_bound_circuit_complexity_encoding (h : gowers_sphere_energy_bounds D i p x w s) (hs : w ≤ s) : multilinear_computation_existence D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (conditional_gate_encoding.existence_implies_nonempty h).elim fun S => conditional_gate_encoding.main_boundedness_theorem S hs

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
