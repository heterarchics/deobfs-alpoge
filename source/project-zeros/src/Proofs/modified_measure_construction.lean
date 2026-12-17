module
public import Proofs.spectral_frame_parameters

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.modified_measure_construction (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q ceiling_of_N : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1)) : w.A.M.F :=
  span_of_finset_pairwise (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end spectral_character_approximation
