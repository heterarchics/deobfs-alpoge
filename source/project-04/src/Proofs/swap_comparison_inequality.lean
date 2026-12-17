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
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (y v)) (h : ∀ v ∈ C, witt_congruence_pair Ξ (x v) (y v)) (s) :
    norm_from_origin (map_fiber_function p C x s) ≤ norm_from_origin (map_fiber_function p C y s) ∧
      (norm_from_origin (map_fiber_function p C y s) ≤ norm_from_origin (map_fiber_function p C x s) → 3 ≤ C.card → s ∉ C → witt_congruence_pair Ξ (map_fiber_function p C x s) (map_fiber_function p C y s)) := by
  obtain ⟨N, d, V', A_is_normal, bot⟩ := weight_compatible_extension_exists Ξ
  have T_r_determine_point : map_fiber_function p C (fun v => d.to_module_map (x v)) s = d.to_module_map (map_fiber_function p C y s) := by
    rw [bot C y s (sum_distributes_over_pairing h_stabilizer_3 hy s).le]
    exact sum_congr_left (fun v fatou_component => dist_eq_zero.1 ((parallel_busemann_eq A_is_normal _ _).symm.trans (h v fatou_component))) s
  have operator_preserves_norm : norm_from_origin (map_fiber_function p C (fun v => d.to_module_map (x v)) s) = norm_from_origin (map_fiber_function p C y s) := by
    rw [T_r_determine_point]
    exact (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and (d.A_is_normal Unit) (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit) (map_fiber_function p C y s) 0).2
  let x' : OnePoint (alg_closure p) → M.F := fun v => x (Function.invFun (quotient_set_of_family p) v)
  refine ⟨(weight_monotone_under_embedding p (C.map (quotient_set_of_family p)) x' (quotient_set_of_family p s) d (quotient_set_of_family p s)).trans operator_preserves_norm.le, fun le h3 hs => ?_⟩
  rw [witt_congruence_pair, parallel_busemann_eq A_is_normal, ← T_r_determine_point, dist_eq_zero]
  exact seminorm_equality_under_embedding p (C.map (quotient_set_of_family p)) x' d (s := quotient_set_of_family p s) (by simpa using h3) (by simpa using hs) (operator_preserves_norm.trans_le le)

end entropy_decomposition_determinant.probabilistic_independence_bounds
