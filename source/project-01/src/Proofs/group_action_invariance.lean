import Proofs.padic_height_step_bounds
import Proofs.group_action_subspaces
import Proofs.ball_limit_convexity

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

section section_scope_13
variable {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ)

theorem app_g_preserves_relation {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limit_under_at_top_def (a.app g S) (a.app g n) = T.limit_under_at_top_def S n := by
  unfold ring_like_structure_on_relation.limit_under_at_top_def
  congr 1
  funext φ
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
  have hp : T.power_sum_product_bound (-φ) S ∈ T.C Unit := T.power_in_span _ _ hS
  have hi : n ⊓ T.power_sum_product_bound (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.power_sum_product_bound g (-φ) S hS, ← a.combine_x g hn hp]
  unfold ring_like_structure_on_relation.top_index
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem sup_commutes_with_app_g {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.app_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end section_scope_13

theorem reduction_preserves_c_unit (A : adelic_structure) (q : Nat.Primes) (S : A.M.Sub Unit) : A.d_minus q S ∈ (A.pl q).T.C Unit :=
  (A.approx_dual_basis q S).1.1

theorem group_action_invariance_2 (A : adelic_structure) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q) (S : A.M.Sub Unit) :
    A.prime_eval_at_point q (act_on_subgroup A g S) (g • n) = A.prime_eval_at_point q S n := by
  unfold adelic_structure.prime_eval_at_point act_on_subgroup
  rw [← A.param_eq_average q g Unit S]
  exact app_g_preserves_relation (A.universal_parametrization_main q) g (reduction_preserves_c_unit A q S) ((A.pl q).T.pointwise_bound Unit n.pt.2)

theorem group_action_invariance_3 (A : adelic_structure) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) :
    A.mod_index q (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g z) = A.mod_index q y z := by
  unfold adelic_structure.mod_index
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
  simp only [admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, ← map_inf, ← A.param_eq_average q g Unit]
  have h := sup_commutes_with_app_g (A.universal_parametrization_main q) g s (fun a => A.d_minus q (y.step a ⊓ z.step (c - a))) fun a => reduction_preserves_c_unit A q _
  rw [h.1, (A.universal_parametrization_main q).rel g _ (reduction_preserves_c_unit A q _) _ h.2]

theorem slice_intersection_rank_bound_group_action_invariance : analytic_diophantine_approximation := by
  intro A d q g n
  refine ⟨fun S => group_action_invariance_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z => group_action_invariance_3 A q g y z⟩
  · unfold local_height
    rw [group_action_invariance_2, act_on_subgroup, d.act g S hS]
  · unfold dual_weighted_def
    rw [d.degree_invariant_under_torsor g hy, (A.embed_equivariant q g y y n).2]

end bounded_height_framework_2.E.compatible_shift_sequences
