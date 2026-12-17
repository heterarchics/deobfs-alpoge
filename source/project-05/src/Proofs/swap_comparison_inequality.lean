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

theorem swap_comparison_inequality {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Ξ h_dense_subspace : M.F} (h_stabilizer_3 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (y v)) (h : ∀ v ∈ C, witt_congruence_pair Ξ (x v) (y v)) (s) :
    norm_from_origin (map_fiber_function p C x s) ≤ norm_from_origin (map_fiber_function p C y s) ∧
      (norm_from_origin (map_fiber_function p C y s) ≤ norm_from_origin (map_fiber_function p C x s) → 3 ≤ C.card → s ∉ C → witt_congruence_pair Ξ (map_fiber_function p C x s) (map_fiber_function p C y s)) := by
  obtain ⟨N, d, V', full_step_window_sub, bot⟩ := weight_compatible_extension_exists Ξ
  have T_r_determine_point : map_fiber_function p C (fun v => d.to_module_map (x v)) s = d.to_module_map (map_fiber_function p C y s) := by
    rw [bot C y s (sum_distributes_over_pairing h_stabilizer_3 hy s).le]
    exact sum_congr_left (fun v boolean_component_weight => dist_eq_zero.1 ((parallel_busemann_eq full_step_window_sub _ _).symm.trans (h v boolean_component_weight))) s
  have operator_preserves_norm : norm_from_origin (map_fiber_function p C (fun v => d.to_module_map (x v)) s) = norm_from_origin (map_fiber_function p C y s) := by
    rw [T_r_determine_point]
    exact (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and (d.full_step_window_sub Unit) (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit) (map_fiber_function p C y s) 0).2
  let x' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → M.F := fun v => x (Function.invFun (onepoint_embedding_zmodp_to_k p) v)
  refine ⟨(weight_monotone_under_embedding p (C.map (onepoint_embedding_zmodp_to_k p)) x' (onepoint_embedding_zmodp_to_k p s) d (onepoint_embedding_zmodp_to_k p s)).trans operator_preserves_norm.le, fun le h3 hs => ?_⟩
  rw [witt_congruence_pair, parallel_busemann_eq full_step_window_sub, ← T_r_determine_point, dist_eq_zero]
  exact seminorm_equality_under_embedding p (C.map (onepoint_embedding_zmodp_to_k p)) x' d (s := onepoint_embedding_zmodp_to_k p s) (by simpa using h3) (by simpa using hs) (operator_preserves_norm.trans_le le)

end entropy_decomposition_determinant.probabilistic_independence_bounds
