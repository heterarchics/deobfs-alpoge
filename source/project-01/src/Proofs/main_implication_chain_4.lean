import Proofs.equiv_polynomial_axioms
import Proofs.finite_support_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer clifford_algebra_representations

theorem main_theorem_implication_chain_2_main_implication_chain_5 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → universal_pointwise_predicate nonsingular_solution_bound := by
  intro f coeff_lift_surjective _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.tofull_closure_structure
  have t := filtered_measure K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have morphism_evaluation_at_points := (coeff_lift_surjective.1 Γ _ (filtered_measure K hT)).1 _ hy
  have c := (coeff_lift_surjective.1 Γ _ (fin_suffix K (filtered_measure K (nat_val_add K hs (const_nat_is_pred 1))) t)).2
  have a1 := term_nat_zero K (f.more.2.2.2 Γ _ _ hN hg)
  have iterated_double_bound_ackermann_five : formula_in_context Γ fun z => ∀ i j, polynomial_data_structure (k z) (D z).y ((D z).g i j) := by
    refine forall_measurable K t fun Δ σ m i hi => forall_measurable K (indexed_family_pullback_along_sigma K m t :) fun Θ τ m' j hj => ?_
    have M := morphism_composition_predicate_morphism_family_closure K m m'
    exact ((f.val_closure_prop Θ _ (indexed_family_pullback_along_sigma K M (filtered_measure K hT) :) _ _ _ (natural_transform_pullback_morphism K M hk :) (analytic_shift_preservation K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (value_function_pullback_along_sigma K m' hi :) hj :)).2.2 :)
  exact (implies_of_pred K a1 (implies_of_pred K p.2.2 (implies_of_pred K (c _ _ _ morphism_evaluation_at_points hF hk).1 (implies_of_pred K (c _ _ _ morphism_evaluation_at_points (p.1 (fun z => (D z).g) hg).1 hk).1 iterated_double_bound_ackermann_five))) :)

end ideal_saturation_main_theorems.E
