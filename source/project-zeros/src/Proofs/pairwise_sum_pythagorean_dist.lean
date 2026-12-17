module

public import Proofs.predicate_height_bounds
public import Proofs.convex_foldr_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem dist_pairwise_sum_pythagorean {σ : Type} [Fintype σ] {J : σ → Finset pair_index_type_entropy_decomposition_determinant}
    (left_kernel_of_one_minus_eps : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (x i) ∧ (x i).step_mean = 0) (hx' : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (x' i) ∧ (x' i).step_mean = 0) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := additive_combinatorics_sieve.pairwise_disjoint_foldr_pythagorean J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => left_kernel_of_one_minus_eps hac)
  rw [← Finset.sum_map_toList]
  exact h

end spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform
