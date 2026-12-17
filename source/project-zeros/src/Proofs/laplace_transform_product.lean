module

public import Proofs.predicate_height_bounds
import Proofs.laplace_transform_product_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem laplace_transform_product_disjoint {N : ℕ} {J : Fin N → Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.finite_step_range_condition (u i)) (hR : ∀ i, step_function_threshold_probabilistic_independence_bounds (u i) R)
    (hw : ∀ i a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(span_of_finset_pairwise Finset.univ u).pushforward_measure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure := by
  have h := (laplace_transform_disjoint_family.laplace_transform_product_over_family left_kernel_of_one_minus_eps hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform
