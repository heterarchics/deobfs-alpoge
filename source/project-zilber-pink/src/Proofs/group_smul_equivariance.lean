import Proofs.bilinear_form_box_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem app_preserves_sub_unit_relation {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.limit_under_at_top_def (a.app g S) (a.app g n) = T.limit_under_at_top_def S n := by
  unfold ring_like_structure_on_relation.limit_under_at_top_def
  congr 1
  funext φ
  have hX : n ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.power_in_span _ _ hS)
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]
  rw [← a.nat_poly_bound_growth_bound_predicates g _ S hS, ← a.good_map_inter g hn (T.power_in_span _ _ hS)]
  unfold ring_like_structure_on_relation.property_R_monotone_with_params
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem B_invariant_under_group_smul (A : masking_structure) (q : Nat.Primes) (g : exists_renaming_subgroup) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.prime_eval_at_point q (A.act_on_subgroup g T) (g • n) = A.B.prime_eval_at_point q T n := by
  unfold structure_tate_data.prime_eval_at_point
  rw [← A.B.param_eq_average q g Unit T]
  exact app_preserves_sub_unit_relation (A.B.universal_parametrization_main q) g (A.B.approx_dual_basis q T).1.1 ((A.filter_add_step q).T.pointwise_bound _ n.pt.2)

theorem equivariance_main_result : equivariance_condition_bilinear_form_box_bounds := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [masking_structure.epsilon_lift, masking_structure.epsilon_lift, A.invariant_under_action_lattice_configuration_box_element g hT, B_invariant_under_group_smul]
  · rw [masking_structure.dual_weighted_def, masking_structure.dual_weighted_def]
    change A.D (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) - Real.log q * (A.filter_add_step q).b (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) (g • n) = _
    rw [A.degree_invariant_under_torsor g hy, (A.and_b_equivariance q g y y n).2]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
