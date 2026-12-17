import Proofs.empty_placeholder_2
import Proofs.eigenform_lattice_structure
import Proofs.lattice_map_compatibility

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def linear_constraints (Ω : Matrix n n ℂ) (φ : pair_of_rational_vectors n → pair_of_rational_vectors n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, affine_transform Ω (replace_form (φ a)) = N *ᵥ affine_transform Ω (replace_form a)

end sigma_decomposition_and_lattice
