module
public import Proofs.mollifier_step_functions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

def weighted_log_distance {A : matroid_structure_entropy_decomposition_determinant_3} (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) filtration_data_field_galois_approximation.o

def field_element_sum {A : matroid_structure_entropy_decomposition_determinant_3} (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def entropy_growth_bound (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def matrix_patch {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, product_finite_type → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun j => t j • kernel_quotient_path_construction W (Z j)

end additive_combinatorics_sieve
