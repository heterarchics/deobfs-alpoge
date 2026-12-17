module

public import Proofs.zeta_approximation_sieve

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.empty_index_triviality

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem empty_type_le_zero {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : approximation_data_field_sieve_construction w (Box Q)) (y : approximation_data_field_sieve_construction w (Box q)) : Le zmod_shift_add ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end spectral_character_approximation.canonical_submodule_pair.empty_index_triviality
