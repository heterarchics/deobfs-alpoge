module

public import Proofs.weight_compatible_extension
public import Proofs.fiber_sum_lipschitz_transfer
import Proofs.admissible_valuation_limit

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime]

theorem swap_comparison_inequality {M : finite_strict_complete_distance.{0} (alg_closure p)} {Ξ h_dense_subspace : M.F} (h_stabilizer_3 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (y v)) (h : ∀ v ∈ C, witt_congruence_pair Ξ (x v) (y v)) (s) :
    hermitian_norm (map_fiber_function p C x s) ≤ hermitian_norm (map_fiber_function p C y s) ∧
      (hermitian_norm (map_fiber_function p C y s) ≤ hermitian_norm (map_fiber_function p C x s) → 3 ≤ C.card → s ∉ C → witt_congruence_pair Ξ (map_fiber_function p C x s) (map_fiber_function p C y s)) := by
  obtain ⟨N, d, V', subring_of_pairs, bot⟩ := weight_compatible_extension_exists Ξ
  have equiv_centers : map_fiber_function p C (fun v => d.to_module_map (x v)) s = d.to_module_map (map_fiber_function p C y s) := by
    rw [bot C y s (sum_distributes_over_pairing h_stabilizer_3 hy s).le]
    exact sum_congr_left (fun v ratio_le_sum_cross => dist_eq_zero.1 ((parallel_busemann_eq subring_of_pairs _ _).symm.trans (h v ratio_le_sum_cross))) s
  have operator_preserves_norm : hermitian_norm (map_fiber_function p C (fun v => d.to_module_map (x v)) s) = hermitian_norm (map_fiber_function p C y s) := by
    rw [equiv_centers]
    exact (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and (d.subring_of_pairs Unit) (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit) (map_fiber_function p C y s) 0).2
  let x' : OnePoint (alg_closure p) → M.F := fun v => x (Function.invFun (ratio_in_field p) v)
  refine ⟨(weight_monotone_under_embedding p (C.map (ratio_in_field p)) x' (ratio_in_field p s) d (ratio_in_field p s)).trans operator_preserves_norm.le, fun le h3 hs => ?_⟩
  rw [witt_congruence_pair, parallel_busemann_eq subring_of_pairs, ← equiv_centers, dist_eq_zero]
  exact seminorm_equality_under_embedding p (C.map (ratio_in_field p)) x' d (s := ratio_in_field p s) (by simpa using h3) (by simpa using hs) (operator_preserves_norm.trans_le le)

end entropy_decomposition_determinant.probabilistic_independence_bounds
