module
public import Proofs.independence_factorization

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem pairwise_independent_iff {Γ : Type} [Fintype Γ] {E₁ E₂ : product_finite_type → Γ} :
    (uniform_random_variable fun ω α => ![E₁, E₂] α ω) ↔ uniform_random_variable (shifted_pair E₁ E₂) :=
  equidistributed_pair_iff

end additive_combinatorics_sieve
