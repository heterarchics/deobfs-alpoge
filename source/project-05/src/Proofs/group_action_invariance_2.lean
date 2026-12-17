import Proofs.bilinear_form_invariance
import Proofs.group_action_subspaces
import Proofs.translated_set_distance

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

theorem app_commutes_with_transform {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.shift_join φ (a.app g S) = a.app g (T.shift_join φ S) := by
  unfold ring_like_structure_on_relation.shift_join
  rw [a.sup g _ hS _ (T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class), a.app_scaling_top]

theorem pairing_invariant_under_map (A : adelic_structure) (ℓ : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (φ : ℝ) (U U' : A.M.Sub Unit) :
    translated_relation_scaled_measure.rel_translated_distance ℓ φ (witt_vector_main_existence A g U) (witt_vector_main_existence A g U') = translated_relation_scaled_measure.rel_translated_distance ℓ φ U U' := by
  have hU : A.map_stab ℓ U ∈ (A.pl ℓ).T.C Unit := (A.approx_dual_basis ℓ U).1.1
  have hU' : A.map_stab ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.approx_dual_basis ℓ U').1.1
  have hW : (A.pl ℓ).T.shift_join φ (A.map_stab ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold ring_like_structure_on_relation.shift_join
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class)
  unfold translated_relation_scaled_measure.rel_translated_distance witt_vector_main_existence
  rw [← A.param_eq_average ℓ g Unit U, ← A.param_eq_average ℓ g Unit U', app_commutes_with_transform (A.universal_parametrization_main ℓ) g φ hU',
    (A.universal_parametrization_main ℓ).rel g _ hU _ hW]

theorem unit_subgroup_invariance_group_action_invariance_2 : equivariant_pair_congruence := by
  intro A g m φ U U'
  unfold strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum
  exact Finset.sum_congr rfl fun ℓ _ => by rw [pairing_invariant_under_map]

end bounded_height_framework.E.global_zeta_properties
