module

public import Proofs.reindexing_error_bounds
public import Proofs.gauss_sum_transfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ]

def box_sum_elim_swap_equiv (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def box_sum_elim_swap_map (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : approximation_data_field_sieve_construction w (Box (Sum.elim A B))) : approximation_data_field_sieve_construction w (Box (Sum.elim B A)) :=
  preimage_2 (box_sum_elim_swap_equiv B A) (matrix_word_data.equiv_is_valid (box_sum_elim_swap_equiv B A)) y

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds
