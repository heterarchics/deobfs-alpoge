module

public import Proofs.box_lift_integral_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)

def box_char_mul_prod {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : approximation_data_field_sieve_construction w (Box Q × Box N) :=
  matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map (lift_zmod_to_box e J u))

end spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
