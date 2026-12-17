import Proofs.bilinear_energy_pairing
import Proofs.group_action_subspaces
import Proofs.ball_limit_convexity
import Proofs.translated_set_distance

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

section section_scope_5
variable {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ)

private theorem app_g_preserves_bilinear_lipschitz_energy_2 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limit_under_at_top_def (a.app g S) (a.app g n) = T.limit_under_at_top_def S n := by
  unfold ring_like_structure_on_relation.limit_under_at_top_def ring_like_structure_on_relation.top_index
  congr 1
  funext φ
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
  have hp := T.power_in_span (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.power_2 g (-φ) S hS, ← a.combine_x g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem app_g_preserves_sup {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.app_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem app_g_preserves_bilinear_lipschitz_energy_3 (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.shift_join φ (a.app g S) = a.app g (T.shift_join φ S) := by
  unfold ring_like_structure_on_relation.shift_join
  rw [a.sup g _ hS _ (T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class), a.app_scaling_top]

end section_scope_5

private theorem in_c_unit (A : adelic_structure) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.map_stab q S ∈ (A.pl q).T.C Unit :=
  (A.approx_dual_basis q S).1.1

private theorem pairing_invariant_under_group_action (A : adelic_structure) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q)
    (S : A.M.Sub Unit) : A.local_weight_at_prime q (group_action_on_subunit_bilinear_lipschitz_energy A g S) (g • n) = A.local_weight_at_prime q S n := by
  unfold adelic_structure.local_weight_at_prime group_action_on_subunit_bilinear_lipschitz_energy
  rw [← A.param_eq_average q g Unit S]
  exact app_g_preserves_bilinear_lipschitz_energy_2 (A.universal_parametrization_main q) g (in_c_unit A q S) ((A.pl q).T.pointwise_bound Unit n.pt.2)

private theorem pairing_invariant_under_torsor_action (A : adelic_structure) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) :
    A.Sub_scaled q (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g z) = A.Sub_scaled q y z := by
  unfold adelic_structure.Sub_scaled
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
  simp only [admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, ← map_inf, ← A.param_eq_average q g Unit]
  have h := app_g_preserves_sup (A.universal_parametrization_main q) g s (fun a => A.map_stab q (y.step a ⊓ z.step (c - a)))
    fun _ => in_c_unit A q _
  rw [h.1, (A.universal_parametrization_main q).rel g _ (in_c_unit A q _) _ h.2]

theorem group_action_invariance_proof : group_action_invariance_bilinear_lipschitz_energy := by
  intro A d q g n
  refine ⟨pairing_invariant_under_group_action A q g n, fun S hS => ?_, fun y hy => ?_, pairing_invariant_under_torsor_action A q g⟩
  · rw [phi_function, phi_function, pairing_invariant_under_group_action, group_action_on_subunit_bilinear_lipschitz_energy, d.act g S hS]
  · rw [dual_function, dual_function, d.degree_invariant_under_torsor g hy, (A.embed_equivariant q g y y n).2]

private theorem distance_invariant_under_group_action_bilinear_lipschitz_energy (A : adelic_structure) (ℓ : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    translated_relation_scaled_measure.rel_translated_distance ℓ φ (group_action_on_subunit_bilinear_lipschitz_energy A g U) (group_action_on_subunit_bilinear_lipschitz_energy A g U') =
      translated_relation_scaled_measure.rel_translated_distance ℓ φ U U' := by
  have hU' := in_c_unit A ℓ U'
  have hW : (A.pl ℓ).T.shift_join φ (A.map_stab ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.power_in_span _ _ ring_like_structure_on_relation.pow_in_class)
  unfold translated_relation_scaled_measure.rel_translated_distance group_action_on_subunit_bilinear_lipschitz_energy
  rw [← A.param_eq_average ℓ g Unit U, ← A.param_eq_average ℓ g Unit U', app_g_preserves_bilinear_lipschitz_energy_3 (A.universal_parametrization_main ℓ) g φ hU',
    (A.universal_parametrization_main ℓ).rel g _ (in_c_unit A ℓ U) _ hW]

theorem discrepancy_group_invariance_proof : discrepancy_group_invariance := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [distance_invariant_under_group_action_bilinear_lipschitz_energy]

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
