import Proofs.theta_function_lattice_3
import Proofs.galois_stabilizer_arithmetic_2
import Proofs.computable_function_closure

namespace group_action_lifting

open galois_stabilizer_arithmetic Height vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def commutes_with_family {k : Type} [Field k] (E : ℚ → k) (θ : pair_of_rational_vectors n → k) (g : k → k) (N : ℕ)
    (U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n) : Prop :=
  (∀ l ∈ growth_condition_transcendence_degree_bounds_6 n, U l ∈ growth_condition_transcendence_degree_bounds_6 n) ∧ ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ growth_condition_transcendence_degree_bounds_6 n → g (E (cross_term_matrix a b)) = E (cross_term_matrix (U a) (U b))

end

end group_action_lifting
