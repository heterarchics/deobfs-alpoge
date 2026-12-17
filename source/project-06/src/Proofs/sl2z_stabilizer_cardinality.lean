module
public import Proofs.j_invariant_surjectivity
public import Proofs.eisenstein_j_invariant_values
public import Proofs.stabilizer_cardinality
public import Proofs.sl2_stabilizer_of_i
public import Proofs.sl2z_stabilizer_of_rho
public import Proofs.mobius_stabilizer

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem stabilizer_cardinality_in_sl2z : stabilizer_cardinality_formula := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (j_invariant_surjectivity.2 UpperHalfPlane.ρ τ).1 (j_invariant_vanishes_at_rho.trans h₀.symm)
    subst hg
    rw [stabilizer_cardinality_invariant, sl2z_stabilizer_of_rho_card]
  · obtain ⟨g, hg⟩ := (j_invariant_surjectivity.2 UpperHalfPlane.I τ).1 (equals_1728.trans h₁.symm)
    subst hg
    rw [stabilizer_cardinality_invariant, card_stabilizer_of_i_is_four]
  · exact stabilizer_cardinality_two h₀ h₁

end valuation_height_bounds_3
