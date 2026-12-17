import Proofs.iterate_height_bound_convergence
import Proofs.triple_lift_iterated_bound
import Proofs.sharp_mordell_height

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances

private theorem single_lift_step_property : single_lift_elimination_bound :=
  secondary_main_theorem_algebraic_independence_bounding derivation_logarithmic_matrix.dual_exists_theorem derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2
    (derivation_logarithmic_matrix.opaque_self_reference_theorem valuation_subring_separation_asserted) derivation_logarithmic_matrix.wronskian_nonvanishing_projection_holds integral_over_ideal.matrix_permutation_nonsingular_polynomial_eliminability_2
    integral_over_ideal.ideal_preservation_property_holds integral_over_ideal.valuation_transfer_property_main integral_over_ideal.valuation_structure_transfer_polynomial_eliminability_2
    height_bound_algebraic_independence.height_comparison_inequality_instance lift_preserves_height_bound_algebraic_independence_bounding_3 lift_preserves_property_b_main Field.existence_of_field_extension_field_extension_transfer Field.main_result_172
    Field.main_result_109 Field.field_jacobian_from_base_theorem Field.field_prop_lift_preservation Field.field_prop_lift_preserves_height_bound
    Field.field_lift_preserves_derivation_closure Field.field_prop_lift_preserves_minimal_polynomial Field.field_lift_preserves_discriminant Field.field_basis_decomposition_holds
    Field.field_combined_lift_preservation Field.field_discriminant_holds Field.field_transcendence_basis_implication Field.field_prop_lift_preserves_integral_bound
    Field.main_theorem_combined_lift_preservation Field.field_prop_lift_preservation_2 Field.main_theorem_field_extension_transfer_2

private theorem double_lift_step_direct_vanishing : double_lift_direct_vanishing :=
  dual_extension_main_theorem.main_combination_theorem_height_reduction_main_theorem growth_hierarchy_axioms_holds dual_extension_main_theorem.to_fin_n dual_extension_main_theorem.graph_property_forward_main

private theorem single_lift_goodness_property_proof_iterated_operator_height_bounds : single_lift_goodness_transfer :=
  tertiary_main_theorem derivation_logarithmic_matrix.dual_exists_theorem derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_3 integral_closure_condition_integral_closure_valuation_correspondence.vanishing_on_nonbranch_image
    chart_data_matrix_quadratic_forms.abstract_height_inequality_instance chart_data_matrix_quadratic_forms.bad_place_height_formula_main_result lift_preserves_height_bound_algebraic_independence_bounding_3 lift_preserves_property_b_main Field.field_prop_lift_preservation
    Field.field_prop_lift_preserves_height_bound constructible_set_conclusion_bundle.main_result_68 constructible_set_conclusion_bundle.implication_chain_step_two_lift constructible_set_conclusion_bundle.implication_chain_step_3_instance
    constructible_set_conclusion_bundle.implication_chain_step_4_holds constructible_set_conclusion_bundle.implication_chain_step_5_height_bound_implication_chain_3 constructible_set_conclusion_bundle.system_uniform_bound_implies_global_bound constructible_set_conclusion_bundle.implication_chain_step_6_instance constructible_set_conclusion_bundle.main_result_height_bound_implication_chain
    constructible_set_conclusion_bundle.main_implication_chain_step_eight constructible_set_conclusion_bundle.implication_chain_step_nine_holds constructible_set_conclusion_bundle.implication_chain_step_10_height_bound_implication_chain_3 constructible_set_conclusion_bundle.lift_implication_step_11
    constructible_set_conclusion_bundle.implication_chain_step_twelve constructible_set_conclusion_bundle.implication_chain_step_13_height_bound_implication_chain_3 constructible_set_conclusion_bundle.main_result_lift_preserves_property constructible_set_conclusion_bundle.property_implies_parametrized_height_bound_height_bound_implication_chain_3

theorem iterate_reaches_height_bounds_at_seven : iterate7_reaches_all_height_bounds_conjunction := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, level_relation i G (iterated_99_composition^[i + j] G) := (growth_hierarchy_axioms_holds _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (growth_hierarchy_axioms_holds _ ih).2.2.1
  have mid : ∀ i j, level_relation j (iterated_99_composition^[i] G) (iterated_99_composition^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : elimination_bound_property (iterated_99_composition^[4] G) :=
    single_lift_step_property _ _ (mid 3 1) (fun _ h => bounded_height_framework.sharp_mordell_instances.triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩) fun _ h => valuation_algebraic_properties_and_monotonicity.triple_lift_gate_property_holds _ _ ⟨h₀, h⟩ hc
  have hn : iterative_reduction_property (iterated_99_composition^[4] G) :=
    lift_preserves_property_c_main _ _ ((growth_hierarchy_axioms_holds _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : level_relation 1 (iterated_99_composition^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact single_lift_goodness_property_proof_iterated_operator_height_bounds _ _ top (fun _ h => bounded_height_framework.sharp_mordell_instances.triple_lift_preserves_property_holds _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => double_lift_step_direct_vanishing _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
