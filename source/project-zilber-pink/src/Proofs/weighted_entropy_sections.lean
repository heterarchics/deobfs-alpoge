module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

def weighted_log_distance {A : matroid_structure_entropy_decomposition_determinant_3} (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) chain_of_boxes.o

def combine_integrals {A : matroid_structure_entropy_decomposition_determinant_3} (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def mutual_info_fano_fintype (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def convex_combination_probabilistic_independence_bounds_3 {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, saturation_set → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun j => t j • gamma_condition W (Z j)

end additive_combinatorics_sieve
