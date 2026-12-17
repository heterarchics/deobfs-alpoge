module

public import Proofs.induced_character_orthogonality_2

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


theorem character_average_equals_invariant_dimension : character_average_equals_invariants := by
  intro G _ _ V _ _ _ ρ
  have kernel_nonzero_2 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero kernel_nonzero_2
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end spectral_character_approximation
