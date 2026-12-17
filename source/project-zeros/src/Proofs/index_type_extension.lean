module

public import Proofs.weight_profile_sieve
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core

open spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

abbrev restricted_index_subtype (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def extend_function_sum_elim {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ → ℤ → ℕ :=
  Sum.elim (shifted_function_by_pair f) (fun i => shifted_frequency_function m f i.1)

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core
