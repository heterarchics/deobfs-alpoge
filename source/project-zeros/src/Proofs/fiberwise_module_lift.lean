module

public import Proofs.combined_shifted_map_entropy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def fiberwise_sum (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (f : κ → quotient_valid_sections L) (b : ι) : quotient_valid_sections L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), f k τ j

def lifted_module_construction (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (f : κ → quotient_valid_sections L) (q' : ℕ) [NeZero q'] (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun b => E.ℛ.sieve_map_definition (E.mk_word (fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b)) q' (full_theorem_hypotheses_bundle b)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
