module
public import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem pairwise_independent_iff {Γ : Type} [Fintype Γ] {E₁ E₂ : saturation_set → Γ} :
    (proper_analytic_action_data fun ω α => ![E₁, E₂] α ω) ↔ proper_analytic_action_data (pair_height_add E₁ E₂) :=
  equidistributed_pair_iff

end additive_combinatorics_sieve
