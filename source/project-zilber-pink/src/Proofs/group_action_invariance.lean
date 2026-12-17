import Proofs.padic_height_step_bounds
import Proofs.group_action_on_subspaces
import Proofs.height_limit_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

section section_scope_13
variable {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ)

theorem app_g_preserves_relation {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limit_under_at_top_def (a.app g S) (a.app g n) = T.limit_under_at_top_def S n := by
  unfold ring_like_structure_on_relation.limit_under_at_top_def
  congr 1
  funext φ
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]
  have hp : T.nat_poly_bound_growth_bound_predicates (-φ) S ∈ T.C Unit := T.power_in_span _ _ hS
  have hi : n ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.nat_poly_bound_growth_bound_predicates g (-φ) S hS, ← a.good_map_inter g hn hp]
  unfold ring_like_structure_on_relation.property_R_monotone_with_params
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem sup_commutes_with_app_g {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.bot_2 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end section_scope_13

theorem reduction_preserves_c_unit (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (S : A.M.Sub Unit) : A.conjugate_tau q S ∈ (A.pl q).T.C Unit :=
  (A.approx_dual_basis q S).1.1

theorem group_action_invariance_2 (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q) (S : A.M.Sub Unit) :
    A.prime_eval_at_point q (act_on_subgroup A g S) (g • n) = A.prime_eval_at_point q S n := by
  unfold matroid_structure_entropy_decomposition_determinant_3.prime_eval_at_point act_on_subgroup
  rw [← A.param_eq_average q g Unit S]
  exact app_g_preserves_relation (A.universal_parametrization_main q) g (reduction_preserves_c_unit A q S) ((A.pl q).T.pointwise_bound Unit n.pt.2)

theorem group_action_invariance_3 (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) :
    A.vec_single_of_vanishing q (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g z) = A.vec_single_of_vanishing q y z := by
  unfold matroid_structure_entropy_decomposition_determinant_3.vec_single_of_vanishing
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
  simp only [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← map_inf, ← A.param_eq_average q g Unit]
  have h := sup_commutes_with_app_g (A.universal_parametrization_main q) g s (fun a => A.conjugate_tau q (y.step a ⊓ z.step (c - a))) fun a => reduction_preserves_c_unit A q _
  rw [h.1, (A.universal_parametrization_main q).rel g _ (reduction_preserves_c_unit A q _) _ h.2]

theorem slice_intersection_rank_bound_group_action_invariance : analytic_diophantine_approximation := by
  intro A d q g n
  refine ⟨fun S => group_action_invariance_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z => group_action_invariance_3 A q g y z⟩
  · unfold epsilon_lift
    rw [group_action_invariance_2, act_on_subgroup, d.act g S hS]
  · unfold dual_weighted_def
    rw [d.degree_invariant_under_torsor g hy, (A.and_b_equivariance q g y y n).2]

end bounded_height_framework.E.global_zeta_properties
