import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
open kz_exponential_property NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def matrix_equivalence_via_linear_map (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : pair_of_rational_vectors n → pair_of_rational_vectors n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, affine_transform Ω' (replace_form (φ a)) = N *ᵥ affine_transform Ω (replace_form a)

end

end sigma_decomposition_and_lattice
