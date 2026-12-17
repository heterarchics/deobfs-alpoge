import Proofs.theta_function_lattice_3
import Proofs.galois_stabilizer_arithmetic_2
import Proofs.computable_function_closure

namespace group_action_lifting

open galois_stabilizer_arithmetic Height vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def linear_map_compatibility_group_action_lifting {k : Type} [Field k] (E : ℚ → k) (θ : pair_of_rational_vectors n → k) (g : k → k) (N : ℕ)
    (U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n) : Prop :=
  (∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry n, U l ∈ integer_lattice_vanishing_ideal_cone_geometry n) ∧ ∀ a, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → g (E (alternating_dot_product a b)) = E (alternating_dot_product (U a) (U b))

end

end group_action_lifting
