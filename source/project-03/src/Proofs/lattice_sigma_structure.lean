import Proofs.lattice_map_compatibility
import Proofs.matrix_theta_equivalence

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
open kz_exponential_property NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_stabilizer_arithmetic} (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linear_map_compatibility_group_action_lifting E θ g.1 N U ∧ ∀ a : pair_of_rational_vectors n, N • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure structure_sigma_decomposition_and_lattice {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n') (N : ℕ) : Prop where
  lin : ∀ i, matrix_equivalence_via_linear_map Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, alternating_dot_product (φ i a) (φ i b) = alternating_dot_product a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, N • φ i a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n'

variable {k M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}
end sigma_decomposition_and_lattice
