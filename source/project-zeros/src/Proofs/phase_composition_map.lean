module
public import Proofs.residue_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.fiber_triple_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def compose_phase_with_d {G : Type} {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N N₁ : ℕ) (γ : G → lifted_state 𝓔 N)
    (D : index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) : G → lifted_state 𝓔 N :=
  fun g => shift_modular (γ g) fun β : is_norm_on_R2 κ m => D ((g, β.1), β.2)

end fiber_triple_weighted_bounds

end spectral_character_approximation.pairing_pattern_structure
