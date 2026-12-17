module

public import Proofs.probabilistic_independence
public import Mathlib.RingTheory.WittVector.Basic

@[expose] public section

namespace spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant

abbrev witt_vector_over_Zp (p : ℕ) [Fact p.Prime] : Type := WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)

end spectral_character_approximation.witt_vector_p_adic_framework
