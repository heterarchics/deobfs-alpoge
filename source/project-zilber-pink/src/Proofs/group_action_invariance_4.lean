import Proofs.bilinear_form_invariance
import Proofs.group_action_on_subspaces
import Proofs.translated_distance_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem app_commutes_with_transform {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.holds_for_small_eta φ (a.app g S) = a.app g (T.holds_for_small_eta φ S) := by
  unfold ring_like_structure_on_relation.holds_for_small_eta
  rw [a.sup g _ hS _ (T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class), a.smul_pow_decomposition]

theorem pairing_invariant_under_map (A : matroid_structure_entropy_decomposition_determinant_3) (ℓ : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (φ : ℝ) (U U' : A.M.Sub Unit) :
    translated_relation_scaled_measure.rel_translated_distance ℓ φ (act_on_subgroup A g U) (act_on_subgroup A g U') = translated_relation_scaled_measure.rel_translated_distance ℓ φ U U' := by
  have hU : A.conjugate_tau ℓ U ∈ (A.pl ℓ).T.C Unit := (A.approx_dual_basis ℓ U).1.1
  have hU' : A.conjugate_tau ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.approx_dual_basis ℓ U').1.1
  have hW : (A.pl ℓ).T.holds_for_small_eta φ (A.conjugate_tau ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold ring_like_structure_on_relation.holds_for_small_eta
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class)
  unfold translated_relation_scaled_measure.rel_translated_distance act_on_subgroup
  rw [← A.param_eq_average ℓ g Unit U, ← A.param_eq_average ℓ g Unit U', app_commutes_with_transform (A.universal_parametrization_main ℓ) g φ hU',
    (A.universal_parametrization_main ℓ).rel g _ hU _ hW]

theorem unit_subgroup_invariance_group_action_invariance_2 : equivariant_pair_congruence := by
  intro A g m φ U U'
  unfold relation_path_of_length.truncated_log_weighted_sum
  exact Finset.sum_congr rfl fun ℓ _ => by rw [pairing_invariant_under_map]

end bounded_height_framework.E.global_zeta_properties
