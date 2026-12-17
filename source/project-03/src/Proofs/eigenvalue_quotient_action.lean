import Proofs.lattice_quotient_structure
import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev group_action_on_matroid (L : intermediate_field_Q_galois_stabilizer_arithmetic) (n : Type) := stabilizer_of_intermediate_field L →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)

def bounded_dependence_structure {L : intermediate_field_Q_galois_stabilizer_arithmetic} (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Φ : group_action_on_matroid L n) : Prop :=
  ∀ τ (a a' : pair_of_rational_vectors n), Φ τ a = a' → ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, c ≠ 0 ∧ (fun b => τ.1 (theta_term_vanishing_ideal_cone_geometry 4 E θ a b)) = c • theta_term_vanishing_ideal_cone_geometry 4 E θ a'

end lattice_reindexing_linear_maps.K

end
