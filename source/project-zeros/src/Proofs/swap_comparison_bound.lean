module

public import Proofs.equivariant_embedding_sum

public import Proofs.weighted_sum_relations

import Proofs.admissible_valuation_limit

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime]

theorem swap_comparison_bound {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Ξ h_dense_subspace : M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (y v)) (h : ∀ v ∈ C, corner_distance_structure Ξ (x v) (y v)) (s) :
    norm_from_origin (fibonacci_map_zmod_p p C x s) ≤ norm_from_origin (fibonacci_map_zmod_p p C y s) ∧
      (norm_from_origin (fibonacci_map_zmod_p p C y s) ≤ norm_from_origin (fibonacci_map_zmod_p p C x s) → 3 ≤ C.card → s ∉ C →
        corner_distance_structure Ξ (fibonacci_map_zmod_p p C x s) (fibonacci_map_zmod_p p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := embedding_preserves_sum_unconditional Ξ
  have hgx : fibonacci_map_zmod_p p C (fun v => d.to_module_map (x v)) s = fibonacci_map_zmod_p p C (fun v => d.to_module_map (y v)) s :=
    sum_congr_fun (fun v boolean_component_weight => dist_eq_zero.mp ((busemann_eq_dist_under_isometry hd _ _).symm.trans (h v boolean_component_weight))) s
  have hfy := hcomm C y s (weighted_sum_projection h_stabilizer_36 hy s).le
  have hny : norm_from_origin (fibonacci_map_zmod_p p C (fun v => d.to_module_map (x v)) s) = norm_from_origin (fibonacci_map_zmod_p p C y s) := by
    rw [hgx, ← hfy, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm]
  refine ⟨(valuation_monotone_under_morphism p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.to_module_map (fibonacci_map_zmod_p p C x s) = fibonacci_map_zmod_p p C (fun v => d.to_module_map (x v)) s :=
    circumcenter_commutes_with_morphism p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold corner_distance_structure
  rw [busemann_eq_dist_under_isometry hd, hfx, hgx, ← hfy, dist_self]

end entropy_decomposition_determinant.probabilistic_independence_bounds
