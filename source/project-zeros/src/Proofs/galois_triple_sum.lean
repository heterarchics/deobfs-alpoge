module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section

open scoped BigOperators

namespace spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_structure_spectral_character_approximation

variable (E : main_structure_spectral_character_approximation L)

def galois_averaged_triple_sum (f : quotient_valid_sections L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
    ∑ k ∈ (Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun k => j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup),
      E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (f (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end main_structure_spectral_character_approximation

end spectral_character_approximation
