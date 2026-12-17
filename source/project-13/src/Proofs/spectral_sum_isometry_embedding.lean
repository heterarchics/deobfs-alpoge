module

public import Proofs.extremal_norm_evaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.partial_spectral_sum_embedding
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : group_action_on_matroid Γ M} {b : group_action_on_matroid Γ N} (i : group_compatible_matroid_morphism a b)
theorem isometry_of_embedding : Isometry i.to_module_map := linear_map_is_isometry _ _
theorem dist_preserved_under_embedding (x y : M.F) : dist (i.to_module_map x) (i.to_module_map y) = dist x y := (isometry_of_embedding i).dist_eq x y
theorem inner_preserved_under_embedding (x y : M.F) : inner_product_form (i.to_module_map x) (i.to_module_map y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y
theorem norm_preserved_under_embedding (x : M.F) : norm_from_origin (i.to_module_map x) = norm_from_origin x := isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ x
theorem add_preserved_under_embedding (x y : M.F) : i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem smul_preserved_under_embedding (t : ℝ≥0) (x : M.F) : i.to_module_map (t • x) = t • i.to_module_map x := isometry_preserves_smul_matroid_filtration_valuation _ _ t x
theorem preserved_under_embedding_partial_spectral_sum_embedding_2 (x : M.F) : (i.to_module_map x).step_mean = x.step_mean := isometry_preserves_component _ _ x
theorem commutes_with_embedding_partial_spectral_sum_embedding_2 (A : ℝ≥0) (x : M.F) : i.to_module_map (x.is_unit_dilation A) = (i.to_module_map x).is_unit_dilation A := isometry_commutes_with_action _ _ A x
theorem preserved_under_embedding_partial_spectral_sum_embedding_3 {x y z : M.F} : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (i.to_module_map x) (i.to_module_map y) (i.to_module_map z) ↔ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x y z := isometry_preserves_ternary_relation_iff _ _
theorem dist_to_preserved (A : ℝ≥0) (x : M.F) : dist (i.to_module_map x) ((i.to_module_map x).is_unit_dilation A) = dist x (x.is_unit_dilation A) := by
  rw [← commutes_with_embedding_partial_spectral_sum_embedding_2, dist_preserved_under_embedding]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem norm_hom_invariant (i : group_compatible_matroid_morphism a b) (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => i.to_module_map (z s)) = norm_at_infty z := invariant_under_hom _ _ z
theorem commutes_with_embedding_partial_spectral_sum_embedding_3 (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : (X.le_map_bounded_linear_combination_extremality_3 i).compose_with_map = i.to_module_map X.compose_with_map :=
  agg_commutes_with_hom p _ _ _ i.hom (i.log_cubed_bound Unit)
theorem preserved_under_embedding_partial_spectral_sum_embedding_5 (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : (X.le_map_bounded_linear_combination_extremality_3 i).scaled_width_nnreal = X.scaled_width_nnreal := by
  rw [full_equivalence_data.scaled_width_nnreal, commutes_with_embedding_partial_spectral_sum_embedding_3, norm_preserved_under_embedding, full_equivalence_data.scaled_width_nnreal]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem lattice_action_compatibility (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : (X.le_map_bounded_linear_combination_extremality_3 i).V' = i.to_module_map X.V' := (add_preserved_under_embedding i _ _).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.partial_spectral_sum_embedding
