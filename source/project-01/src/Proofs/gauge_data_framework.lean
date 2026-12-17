import Proofs.effective_nullstellensatz

noncomputable section

open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B

namespace ideal_saturation_main_theorems.C

def prop_galois_descent : Prop := universal_property_holds_for_all_ab fun Γ _ _ _ _ G => ∀ n d m e, prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ d → prime_ideal_with_homogeneous_conditions Γ m → prime_ideal_with_homogeneous_conditions Γ e →
  (formula_in_context Γ fun z => prime_ideal_property (e z) (G z)) ∧ formula_in_context Γ fun z => linear_independence_condition_effective_nullstellensatz_framework (n z) (d z) (m z) (e z) (G z)

def prop_frobenius_type : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), prime_ideal_with_homogeneous_conditions Γ E →
  prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ y → vec_2 Γ τ → formula_in_context Γ fun a => existence_of_structured_data_effective_nullstellensatz_framework (E a) (b a) (y a) (τ a)

def prop_taylor_approximation : Prop := uniform_predicate fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ τ →
  formula_in_context Γ fun z => nonvanishing_wronskian_condition (D z).n (k z) (D z).G (D z).y (τ z)

structure structure_gauge_data : Prop extends ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer, environment_bundle where
  hilbert_nullstellensatz_2 : homogeneous_ideal_nullstellensatz
  conductor : integrally_closed_adjoin
  smooth_case_iff_characterization : nondegenerate_implies_isolated_zero
  bounded_degree_equiv : bounded_degree_equiv_alg_closed
  homogeneous_implication : homogeneous_generation_property_main_implication_chain_5
  matrix_inverse_bound_2 : matrix_inverse_bound
  ideal_divisor_exists : ideal_divisor_existence
  monotone_majorization_2 : monotone_majorization
  chain_step_5 : number_field_height_bound_main_implication_chain_5
  valuation_bound_adjoin : valuation_bound_under_adjoin
  valuation_divisibility_axioms : good_point_uniqueness_and_base_change
  good_point_exists : existence_good_point_prime_generates
  exists_derivation_on_quotient_by_principal_ideal : mordell_heights_and_laurent_derivatives
  ring_hom_eq_ratios : ring_hom_equality_on_ratios
  existence_of_frame_main : valuation_reduction_lift
  bounded_degree_growth : bounded_degree_growth_ideal_saturation_main_theorems
  traceDual : derivation_frame_existence.trace_span_decomposition
  hull : derivation_frame_existence.minkowski_lattice_approximation
  level : transcendence_main_conjectures.field_data.bounded_height_number_field_conditions
  maps : transcendence_main_conjectures.field_data.rational_point_structure

structure structure_extended_data : Prop extends analytic_data where
  equiv_main_axioms_2 : equiv_main_axioms
  h_equiv_ring_ops_closed : equiv_ring_operations_closed
  equiv_resultant_prop : equiv_resultant_property

structure structure_full_framework : Prop where
  gauge : structure_gauge_data → subadditive_monotone_functional
  galois_descent : structure_gauge_data → subadditive_monotone_functional → galois_descent_statement
  counting_function_def : structure_gauge_data → generation_and_divisibility
  inductive_step_framework : structure_gauge_data → subadditive_monotone_functional → generation_and_divisibility → inductive_step_statement_effective_nullstellensatz_framework
  prime_gen_criterion : structure_gauge_data → prime_generation_criterion
  galois_descent_prop : structure_extended_data → prop_galois_descent
  h_frobenius_type : structure_extended_data → prop_frobenius_type
  prop_taylor_approximation_2 : structure_extended_data → prop_taylor_approximation
  main_implication_25 : structure_extended_data → prop_galois_descent → prop_frobenius_type → prop_taylor_approximation → universal_pointwise_predicate main_implication_effective_nullstellensatz_framework_2
  eventual_prop : structure_gauge_data → derivation_valuation_decomposition → eventual_property_via_valuation
  transfer_property : structure_gauge_data → ring_homomorphism_transfer_property
  bounded_abs_value : structure_gauge_data → bounded_absolute_value_estimate
  gauge_implies : structure_gauge_data → eventual_homogeneous_form_property
  height_bound_9 : structure_gauge_data → height_bound_from_form_property
  ideal_generation : structure_gauge_data → ideal_generation_and_covering
  effective_nullstellensatz_3 : structure_gauge_data → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → galois_descent_statement → prime_generation_criterion → eventual_property_via_valuation → ring_homomorphism_transfer_property → eventual_homogeneous_form_property → ideal_generation_and_covering → E.distance_completeness main_implication_effective_nullstellensatz_framework_2
  main_implication_chain_12 : structure_gauge_data → inductive_step_statement_effective_nullstellensatz_framework → prime_generation_criterion → ring_homomorphism_transfer_property → computable_height_bound_number_field → height_bound_from_form_property → ideal_generation_and_covering → representable_via main_implication_effective_nullstellensatz_framework_2 → height_bound_from_generators
  gauge_to_transformation_bound : structure_gauge_data → ideal_transformation_bound
  ideal_height_via_spectrum : structure_gauge_data → height_bound_from_generators → ideal_transformation_bound → ideal_height_bound_via_spectrum
  gauge_data : structure_gauge_data → ideal_height_bound_via_spectrum → finite_ideal_covering
  gauge_to_automorphism_count : structure_gauge_data → bounded_automorphism_count
  gauge_bound_field : structure_gauge_data → finite_intermediate_field_bound
  gauge_data_bound : structure_gauge_data → intermediate_field_family_bound
  effective : structure_gauge_data → ideal_height_bound_via_spectrum → finite_ideal_covering → bounded_automorphism_count → finite_intermediate_field_bound → intermediate_field_family_bound → global_computable_selection_property.reduction_axioms
  inst : structure_gauge_data → global_computable_selection_property.height_spectrum_approximation_condition

theorem property_from_good (o : structure_gauge_data) (f : structure_extended_data) (q : structure_full_framework) (pointwise_eq_of_set_family : E.computable_fin_encoding) (valuation_transfer_2 : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (h_deriv_val_decomp : derivation_valuation_decomposition)
    (h_height_bound_38 : computable_height_bound_number_field) : global_computable_selection_property.reduction_axioms :=
  have gauge_at_o := q.gauge o
  have q_applied_15 := q.galois_descent o gauge_at_o
  have counting_def := q.counting_function_def o
  have h_q_apply_6 := q.inductive_step_framework o gauge_at_o counting_def
  have q_applied_18 := q.prime_gen_criterion o
  have h_q_apply_22 := q.galois_descent_prop f
  have h_q_applied_8 := q.h_frobenius_type f
  have h_q_apply_2 := q.prop_taylor_approximation_2 f
  have h_q_applied_14 := q.main_implication_25 f h_q_apply_22 h_q_applied_8 h_q_apply_2
  have h_applied_16 := q.eventual_prop o h_deriv_val_decomp
  have h_q_5 := q.transfer_property o
  have h_q_eval := q.gauge_implies o
  have q_eval_3 := q.height_bound_9 o
  have h_q_bound_5 := q.ideal_generation o
  have h_applied_30 := q.effective_nullstellensatz_3 o valuation_transfer_2 q_applied_15 q_applied_18 h_applied_16 h_q_5 h_q_eval h_q_bound_5
  have h_pointwise_eq := pointwise_eq_of_set_family _ h_q_applied_14 h_applied_30
  have h_applied_21 := q.main_implication_chain_12 o h_q_apply_6 q_applied_18 h_q_5 h_height_bound_38 q_eval_3 h_q_bound_5 h_pointwise_eq
  have h_q_applied := q.gauge_to_transformation_bound o
  have h_eval_eq_7 := q.ideal_height_via_spectrum o h_applied_21 h_q_applied
  have h_composition := q.gauge_data o h_eval_eq_7
  have h_q_witness_2 := q.gauge_to_automorphism_count o
  have h_composed_3 := q.gauge_bound_field o
  have q_eval_4 := q.gauge_data_bound o
  have h_effective := q.effective o h_eval_eq_7 h_composition h_q_witness_2 h_composed_3 q_eval_4
  h_effective

end ideal_saturation_main_theorems.C
