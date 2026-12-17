import Proofs.axiom_bundle_consequences
import Proofs.conjunction_from_growth_bound
import Proofs.lie_algebra_span_density_2

set_option autoImplicit false
namespace combined_hypotheses_implications
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.J combined_hypotheses_consequences
theorem scaling (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) {P : Prop} (k : ∀ F, (∀ i ≤ 99, sufficient_hypotheses_structure (iterate_99^[i] F) ∧ self_referential_property (iterate_99^[i] F) ∧ auxiliary_field_reduction (iterate_99^[i] F)) → P) : P :=
  have o : axiom_bundle := ⟨h⟩
  (universal_constructible_structure_exists (prop_of o)).elim fun S n => use 14 fun F e g l => k (iterate_99^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨ad_cubic_commute.at g l _ (by decide) (by omega), iterate_F_bounded_by_ack18 e _ (by decide) (by omega)⟩, prop_of o,
      (prop_at_one_3 o).at g l _ (by decide) (by omega), (mod13_index802_property o S n).at g l _ (by decide) (by omega),
      (existence_result_index14_bound817 o S n).at g l _ (by decide) (by omega)⟩, (prop_g_at_index_three_from_structure o).at g l _ (by decide) (by omega),
      (existence_result_index13_bound1 o).at g l _ (by decide) (by omega)⟩
theorem universal_ackermann_bound (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : field_jacobian_criterion_main := scaling h fun _ k => analytic_homogeneous_polynomial_framework.universal_ackermann_bound (exists_witness_bounded_search_witness h) _ (k 0 (by decide)).1
theorem subgroup_finiteness_property_base (o : field_axiom_consequences.axiom_bundle) : B.efficient_domain_existence :=
  have v := U.holds_free_lattice_evaluation.S_squared_difference_bound o
  B.dependence_transfer.subgroup_finiteness_property_base v.n1 (field_axiom_consequences.prop_F_holds_axiom_bundle_derivations_10 o) (field_axiom_consequences.prop_F_holds_axiom_bundle_derivations_11 o) v.proj_second_component v.p2 v.lv v.le_H_plus_one_times_pi v.action_preserves_subspace_and_rank v.al v.main_bounded_result v.fintype_index v.ho v.embed_to_r_vector v.theta_specialization v.sp v.mul_e2_eq_self
theorem theta_zeta_existence (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : existence_of_theta_zeta_configuration :=
  have o := exists_witness_bounded_search_witness h
  scaling h fun F k => Q.main_construction_result_lie_algebra_span_density (field_axiom_consequences.implies_axiom_bundle_field_properties_4 o) (field_axiom_consequences.field_structure_lie_algebra_invariant_property o) (field_axiom_consequences.complementary_submodule_orthogonality_axiom_bundle_field_properties o) (field_axiom_consequences.subobject_property_three_instance o) (field_axiom_consequences.automorphic_function_algebra_from_structure o)
    (field_axiom_consequences.subobject_property_four_instance o) (field_axiom_consequences.growth_bound_and_summability_from o) (field_axiom_consequences.function_space_separation_from o) (field_axiom_consequences.object_implies_property_b2 o) (field_axiom_consequences.torsion_base_equivalence_from o) (subgroup_finiteness_property_base o) (field_axiom_consequences.height_submodule_existence_from_axioms o)
    (fast_growing_bounds_algebraic.F.holds_free_lattice_evaluation.closure_transfer_across_spans o) (fast_growing_bounds_algebraic.F.holds_free_lattice_evaluation.apply_group_element_at_index o) F (k 0 (by decide)).1.to_onnf_abbrev.1 (iterate_three_eq_compose F ▸ (k 3 (by decide)).2.1) (iterate_four_eq_compose F ▸ (k 4 (by decide)).1)
end combined_hypotheses_implications
