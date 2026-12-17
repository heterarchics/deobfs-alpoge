module

public import Proofs.extremal_evaluation_infinity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.partial_spectral_sum_embedding
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : group_action_on_matroid Γ M} {b : group_action_on_matroid Γ N} (i : equivariant_morphism_structure a b)
theorem isometry_of_embedding : Isometry i.to_module_map := linear_map_is_isometry _ _
theorem dist_preserved_under_embedding (x y : M.F) : dist (i.to_module_map x) (i.to_module_map y) = dist x y := (isometry_of_embedding i).dist_eq x y
theorem inner_preserved_under_embedding (x y : M.F) : fin_sum_inclusion (i.to_module_map x) (i.to_module_map y) = fin_sum_inclusion x y := preserves_inner_product _ _ x y
theorem norm_preserved_under_embedding (x : M.F) : p_adic_norm_formula (i.to_module_map x) = p_adic_norm_formula x := isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ x
theorem hom_preserves_binary_op (x y : M.F) : i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem hom_preserves_smul (t : ℝ≥0) (x : M.F) : i.to_module_map (t • x) = t • i.to_module_map x := map_preserves_smul _ _ t x
theorem preserved_under_embedding_partial_spectral_sum_embedding_2 (x : M.F) : (i.to_module_map x).step_mean = x.step_mean := preserves_valuation _ _ x
theorem commutes_with_embedding_partial_spectral_sum_embedding_2 (A : ℝ≥0) (x : M.F) : i.to_module_map (x.is_rat_trunc A) = (i.to_module_map x).is_rat_trunc A := isometry_commutes_with _ _ A x
theorem triple_relation_invariant_under_embedding {x y z : M.F} : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (i.to_module_map x) (i.to_module_map y) (i.to_module_map z) ↔ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x y z :=
  preserves_relation_matroid_filtration_valuation_3 _ _
theorem dist_to_preserved (A : ℝ≥0) (x : M.F) : dist (i.to_module_map x) ((i.to_module_map x).is_rat_trunc A) = dist x (x.is_rat_trunc A) := by
  rw [← commutes_with_embedding_partial_spectral_sum_embedding_2, dist_preserved_under_embedding]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem norm_morphism_invariant (i : equivariant_morphism_structure a b) (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => i.to_module_map (z s)) = norm_at_infty z :=
  height_invariant_under_homomorphism _ _ z
theorem commutes_with_embedding_partial_spectral_sum_embedding_4 (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : (X.map_isometry_bounded_linear_combination_extremality_2 i).compose_with_map = i.to_module_map X.compose_with_map := by
  simp [full_equivalence_data.compose_with_map, evaluate_at_infty, equivariant_morphism_structure.to_module_map, commorphism_preserves_weighted_sum]
theorem invariant_under_embedding_partial_spectral_sum_embedding (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : (X.map_isometry_bounded_linear_combination_extremality_2 i).scaled_length = X.scaled_length := by
  simp [full_equivalence_data.scaled_length, commutes_with_embedding_partial_spectral_sum_embedding_4, norm_preserved_under_embedding]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem V_prime_commutes_with_embedding (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : (X.map_isometry_bounded_linear_combination_extremality_2 i).V' = i.to_module_map X.V' :=
  (hom_preserves_binary_op i _ _).symm
end entropy_decomposition_determinant.probabilistic_independence_bounds.partial_spectral_sum_embedding
