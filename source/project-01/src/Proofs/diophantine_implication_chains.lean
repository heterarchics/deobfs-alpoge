import Proofs.prime_ideal_approximation

open derivation_frame_existence ideal_saturation_main_theorems.B

namespace ideal_saturation_main_theorems.D

structure base_hypotheses_bundle : Prop extends auxiliary_data_spectral_sl2_analytic where
  local_ring_unit_property_2 : local_ring_unit_property
  prop_fg_over_q : derivation_frame_existence.property_from_finitely_generated_over_q
  f_is_additive : W.entropy_admissibility
  alg_closed_nonvanishing : W.alg_closed_nonvanishing_property

structure extended_hypotheses_bundle : Prop extends ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer where
  valuation_bound_adjoin : valuation_bound_under_adjoin
  axiom_structure_exists_2 : axiom_structure_exists
  valuation_divisibility_axioms : good_point_uniqueness_and_base_change
  good_point_exists : existence_good_point_prime_generates
  spec_transfer : specialization_property_ambient_hypotheses_valuation_transfer_3
  exists_derivation_on_quotient_by_principal_ideal : mordell_heights_and_laurent_derivatives
  uniform_spec_transfer : uniform_specialization_over_algebraically_closed
  finiteness_statement_2 : finiteness_of_family_statement

structure main_implication_chain_main_implication_chain_4_4 : Prop where
  main_implication_15 : base_hypotheses_bundle → finite_set_height_bound_main_implication_chain_4 → transcendence_basis_height_finiteness → transcendence_criterion_statement
  base_hyp_implies_vanishing : base_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero
  base_implies_finite_fiber : base_hypotheses_bundle → approximation_with_finite_fiber
  finite_image_prop : base_hypotheses_bundle → approximation_with_finite_fiber → compactness_like_property_main_implication_chain_4
  summand : base_hypotheses_bundle → homogeneous_span_and_approximation
  content : base_hypotheses_bundle → homogeneous_span_and_approximation → prime_ideal_approximation_property_main_implication_chain_4
  proper : base_hypotheses_bundle → system_compactness_condition
  span_implies_generating : base_hypotheses_bundle → system_compactness_condition → span_implies_generating_set_property
  h_main_implication_12 : base_hypotheses_bundle → ideal_generation_from_finite_set_main_implication_chain_4_2
  radical_ideal_recovery_2 : base_hypotheses_bundle → homogeneous_span_and_approximation → radical_ideal_recovery
  bezout_exists : base_hypotheses_bundle → prime_ideal_approximation_property_main_implication_chain_4 → system_compactness_condition → ideal_generation_from_finite_set_main_implication_chain_4_2 → existence_of_bezout_certificate
  uniform_degree_bound : base_hypotheses_bundle → homogeneous_span_and_approximation → span_implies_generating_set_property → ideal_generation_from_finite_set_main_implication_chain_4_2 → radical_ideal_recovery → existence_of_bezout_certificate → uniform_degree_bound_existence
  fiber_action_on_point : base_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero → rational_parametrization_with_matrix_identity
  bounded_gl_orbit : base_hypotheses_bundle → bounded_gl_orbit_property
  vanishing_implication : base_hypotheses_bundle → (∀ a, 0 < a → height_bounds_and_homogenization a 0) → property_equivalence_existence → ideal_saturation_main_theorems.main_frame_existence_theorem → height_bound_via_frame → ∀ a, 0 < a → vanishing_to_gl_transform a 0
  vanishing_to_gl : base_hypotheses_bundle → prop_valuation_transfer_condition → height_bound_via → ∀ a b, 0 < a → 0 < b → vanishing_to_gl_transform a b
  main_implication_17 : base_hypotheses_bundle → transcendence_criterion_statement → compactness_like_property_main_implication_chain_4 → rational_parametrization_with_matrix_identity → bounded_gl_orbit_property → finite_orbit_finiteness_condition
  stab_finiteness : base_hypotheses_bundle → stabilizer_finiteness_condition
  main_implication_22 : base_hypotheses_bundle → valuation_matrix_scalar_condition
  main_implication_19 : base_hypotheses_bundle → valuation_matrix_scalar_condition → valuation_galois_twist_scalar_condition
  finite_classification_condition : base_hypotheses_bundle → stabilizer_finiteness_condition → valuation_galois_twist_scalar_condition → finite_classification_over_K_condition
  linear : base_hypotheses_bundle → uniform_degree_bound_existence → finite_orbit_finiteness_condition → finite_classification_over_K_condition → ∀ a b, 0 < a → vanishing_to_gl_transform a b → finite_bertini_kolmogorov_classification_2.theta_algebraicity_bound_property a b

structure second_branch_implication_chain : Prop where
  branch_implication_3 : extended_hypotheses_bundle → derivation_decomposition_with_jacobian_ambient_hypotheses_valuation_transfer → algebraic_independence_valuation_transfer_main_implication_chain_4
  universal_parametrization_main : extended_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero → universal_polynomial_system_condition
  ideal_decomp_val_cond : extended_hypotheses_bundle → homogeneous_span_and_approximation → span_implies_generating_set_property → ideal_decomposition_and_valuation_condition
  second_branch_impl : extended_hypotheses_bundle → specialization_nonvanishing_condition
  second_branch_impl_2 : extended_hypotheses_bundle → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → height_bound_via → transcendence_criterion_statement → compactness_like_property_main_implication_chain_4 → universal_polynomial_system_condition → ideal_decomposition_and_valuation_condition → specialization_nonvanishing_condition → finite_witness_set_for_chi_condition
  components : extended_hypotheses_bundle → minimal_prime_specialization
  valuation_extension_condition : extended_hypotheses_bundle → prime_ideal_approximation_property_main_implication_chain_4 → valuation_extension_existence_condition
  derivation_bound_chain : extended_hypotheses_bundle → prime_ideal_approximation_property_main_implication_chain_4 → system_compactness_condition → derivation_valuation_bound_condition_main_implication_chain_4
  branch_implication : extended_hypotheses_bundle → valuation_subring_uniqueness_under_derivations
  branch_implication_2 : extended_hypotheses_bundle → galois_aut_of_finite_order_trivial
  ring_aut_eq_ratios : extended_hypotheses_bundle → valuation_extension_existence_condition → derivation_valuation_bound_condition_main_implication_chain_4 → valuation_subring_uniqueness_under_derivations → galois_aut_of_finite_order_trivial → ring_automorphism_equality_from_ratios
  holds : extended_hypotheses_bundle → finite_witness_set_for_chi_condition → minimal_prime_specialization → ring_automorphism_equality_from_ratios → finite_bertini_kolmogorov_classification_2.effective_bounded_finiteness

theorem combined_height_bound_existence_computable_enumeration_number_fields (o : base_hypotheses_bundle) (q : main_implication_chain_main_implication_chain_4_4) (h_finite_set_height_bound : finite_set_height_bound_main_implication_chain_4) (h_transcendence_basis_finite : transcendence_basis_height_finiteness) :
    ∀ a b, 0 < a → vanishing_to_gl_transform a b → finite_bertini_kolmogorov_classification_2.theta_algebraicity_bound_property a b :=
  have q_applied_result_3 := q.main_implication_15 o h_finite_set_height_bound h_transcendence_basis_finite
  have h_q_apply_33 := q.base_hyp_implies_vanishing o
  have q_eval := q.base_implies_finite_fiber o
  have h_q_bound_8 := q.finite_image_prop o q_eval
  have h_summand := q.summand o
  have h_content := q.content o h_summand
  have h_proper := q.proper o
  have h_q_evaluation := q.span_implies_generating o h_proper
  have h_q_apply_10 := q.h_main_implication_12 o
  have h_applied_7 := q.radical_ideal_recovery_2 o h_summand
  have h_q_result_4 := q.bezout_exists o h_content h_proper h_q_apply_10
  have h_quadratic_form_2 := q.uniform_degree_bound o h_summand h_q_evaluation h_q_apply_10 h_applied_7 h_q_result_4
  have h_weighted_sum_3 := q.fiber_action_on_point o h_q_apply_33
  have h_q := q.bounded_gl_orbit o
  have h_applied_32 := q.main_implication_17 o q_applied_result_3 h_q_bound_8 h_weighted_sum_3 h_q
  have h_q_value := q.stab_finiteness o
  have h_q_comp := q.main_implication_22 o
  have q_3 := q.main_implication_19 o h_q_comp
  have q_applied_10 := q.finite_classification_condition o h_q_value q_3
  have linear_composed := q.linear o h_quadratic_form_2 h_applied_32 q_applied_10
  linear_composed

theorem main_implication_theorem (o : base_hypotheses_bundle) (o' : extended_hypotheses_bundle) (q : main_implication_chain_main_implication_chain_4_4) (q' : second_branch_implication_chain) (h_finite_set_height_bound : finite_set_height_bound_main_implication_chain_4) (h_transcendence_basis_finite : transcendence_basis_height_finiteness)
    (valuation_transfer_2 : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (height_bound_11 : height_bound_via) : finite_bertini_kolmogorov_classification_2.effective_bounded_finiteness :=
  have q_applied_result_3 := q.main_implication_15 o h_finite_set_height_bound h_transcendence_basis_finite
  have h_q_apply_33 := q.base_hyp_implies_vanishing o
  have q_eval := q.base_implies_finite_fiber o
  have h_q_bound_8 := q.finite_image_prop o q_eval
  have h_summand := q.summand o
  have h_content := q.content o h_summand
  have h_proper := q.proper o
  have h_q_evaluation := q.span_implies_generating o h_proper
  have h_param_17 := q'.universal_parametrization_main o' h_q_apply_33
  have h_q_applied_9 := q'.ideal_decomp_val_cond o' h_summand h_q_evaluation
  have h_q_proj := q'.second_branch_impl o'
  have h_q_prime_apply := q'.second_branch_impl_2 o' valuation_transfer_2 height_bound_11 q_applied_result_3 h_q_bound_8 h_param_17 h_q_applied_9 h_q_proj
  have h_q_components := q'.components o'
  have q_prime_cond := q'.valuation_extension_condition o' h_content
  have h_q_prime_apply_2 := q'.derivation_bound_chain o' h_content h_proper
  have h_q_prime_applied := q'.branch_implication o'
  have h_eval := q'.branch_implication_2 o'
  have q_prime_apply := q'.ring_aut_eq_ratios o' q_prime_cond h_q_prime_apply_2 h_q_prime_applied h_eval
  have h_q_holds := q'.holds o' h_q_prime_apply h_q_components q_prime_apply
  h_q_holds

end ideal_saturation_main_theorems.D
