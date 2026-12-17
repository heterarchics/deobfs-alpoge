module

public import Proofs.divisor_triple_upper_half
public import Proofs.eisenstein_modular_function
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace modular_forms_q_expansion

def class_polynomial (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ divisors_antidiagonal_triple_set m, (X - C (e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)))

end modular_forms_q_expansion
