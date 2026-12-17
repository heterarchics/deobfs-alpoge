module
public import Mathlib
public import Proofs.house_bound_coefficients

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace additive_combinatorics_sieve.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def shift_vector (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end additive_combinatorics_sieve.Field
