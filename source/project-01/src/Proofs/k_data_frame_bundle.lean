import Proofs.derivation_valuation_frame
import Proofs.local_data_structures

namespace ideal_saturation_main_theorems.K

structure k_data_bundle_structure : Prop extends reduced_local_data_structure where
  derivation_axioms_2 : derivation_frame_existence.derivation_axioms
  E_element_sum_zero : derivation_frame_existence.filter_structure_shift_lift_convexity
  finite_cover_val_subring : derivation_frame_existence.finite_cover_valuation_subring
  log_deriv_decomp : derivation_frame_existence.logarithmic_derivative_decomposition
  global_frame : derivation_frame_existence.global_frame_existence_property
  dvr_characterization_of_range : ideal_saturation_main_theorems.discrete_val_ring_membership
  noetherian_prop : ideal_saturation_main_theorems.noetherian_property_ideal_saturation_main_theorems
  derivation_preserves_integral_2 : ideal_saturation_main_theorems.derivation_preserves_integral
  c_prime_is_valid : ideal_saturation_main_theorems.structure_differentiable_at_zero
  rings : ideal_saturation_main_theorems.finite_set_extension_ideal_saturation_main_theorems
  derivation_valuation_main_2 : ideal_saturation_main_theorems.derivation_valuation_main
  finite_adjoin_covering : B.finite_adjoin_valuation_covering
  main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension
  div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework
  valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework
  height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework
  rel : derivation_approximation_framework.poly_property_implication
  to_function : derivation_approximation_framework.main_height_theorem_statement
  pow : derivation_approximation_framework.steinberg_definition
  eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework
  galois_fixed_matrix_entries : derivation_approximation_framework.valuation_ring_special_element_existence
  shift_deriv : derivation_approximation_framework.analytic_divisor_factorization
  implies_valuation_bound_transcendence_basis_replacement : derivation_approximation_framework.valuation_over_or_comap
  tag_of : derivation_approximation_framework.uniform_bounded_property
  differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition
  namespace_derivation_extension_result : derivation_approximation_framework.def_factorization_condition
  main_result_from_power_and_bound : derivation_approximation_framework.def_witness_condition_B
  valuation_bounded_approximation_from_factorization : valuation_height_framework.valuation_bounded_approximation_property

structure k_frame_data : Prop where
  fields : k_data_bundle_structure → derivation_extension_lattice_reduction
  transformed_tuple : k_data_bundle_structure → valuation_extension_compatibility
  atlas : k_data_bundle_structure → derivation_extension_lattice_reduction → atlas_data
  bounded_linear_rep : k_data_bundle_structure → rational_cone_dichotomy
  ext_val : k_data_bundle_structure → extension_of_nonarchimedean_valuation
  germ : k_data_bundle_structure → Germ
  main_result_instance_1_algebraic_number_theory_minkowski_2 : k_data_bundle_structure → atlas_data → rational_cone_dichotomy → extension_of_nonarchimedean_valuation → Germ → extension_to_larger_index
  positive : k_data_bundle_structure → derivation_independence_property
  slope_lattice_derivation : k_data_bundle_structure → nonzero_slope_implies_lattice_existence_derivation_valuation_framework_3
  construct_jacket_instance : k_data_bundle_structure → combinatorial_structure_probabilistic_independence_bounds_2
  h_weight_limit : k_data_bundle_structure → polynomial_growth_of_powers
  count : k_data_bundle_structure → polynomial_growth_of_powers → noetherian_fiberwise_analysis
  constants : k_data_bundle_structure → valuation_aeval_commutes
  restrict : k_data_bundle_structure → iterative_approximation_estimates
  valuation_property : k_data_bundle_structure → algebraic_element_valuation_property
  k_data_bundle : k_data_bundle_structure → valuation_extension_with_triviality
  poly_mem_under_val : k_data_bundle_structure → polynomial_membership_under_valuation
  opaque_implication_from_three_hypotheses : k_data_bundle_structure → valuation_subring_compatibility_derivation_valuation_framework
  diagonal : k_data_bundle_structure → valuation_extension_with_triviality → polynomial_membership_under_valuation → valuation_subring_compatibility_derivation_valuation_framework → decomposition_data_ball_containment_transcendence
  contra : k_data_bundle_structure → nonexistence_under_flatness
  sub_prop : k_data_bundle_structure → extension_to_larger_index → derivation_independence_property → nonzero_slope_implies_lattice_existence_derivation_valuation_framework_3 → combinatorial_structure_probabilistic_independence_bounds_2 → noetherian_fiberwise_analysis → valuation_aeval_commutes → iterative_approximation_estimates → algebraic_element_valuation_property → decomposition_data_ball_containment_transcendence → nonexistence_under_flatness → main_valuation_theorem_finite_bertini_kolmogorov
  h_frame_3 : k_data_bundle_structure → derivation_extension_lattice_reduction → valuation_extension_compatibility → valuation_subring_transcendence_property
  valuation_bound_main_statement_holds : k_data_bundle_structure → derivation_extension_lattice_reduction → valuation_extension_compatibility → exterior_power_derivations
  auxiliary_mvpoly_construction : k_data_bundle_structure → derivation_extension_lattice_reduction → algebraic_independence_valuation_condition
  multi_valuation_chain : k_data_bundle_structure → algebraic_element_valuation_property → main_valuation_theorem_finite_bertini_kolmogorov → valuation_subring_transcendence_property → exterior_power_derivations → algebraic_independence_valuation_condition → multi_subalgebra_valuation_integrality
  toFrame : k_data_bundle_structure → multi_subalgebra_valuation_integrality → finite_set_valuation_frame_property

theorem main_composite_bound (o : k_data_bundle_structure) (q : k_frame_data) : main_valuation_theorem_finite_bertini_kolmogorov ∧ finite_set_valuation_frame_property :=
  have q_fields := q.fields o
  have transformed_tuple_2 := q.transformed_tuple o
  have atlas_chart := q.atlas o q_fields
  have q_eval_o := q.bounded_linear_rep o
  have q_eval_2 := q.ext_val o
  have h_admissible_2 := q.germ o
  have h_minkowski := q.main_result_instance_1_algebraic_number_theory_minkowski_2 o atlas_chart q_eval_o q_eval_2 h_admissible_2
  have h_positive := q.positive o
  have h_q_apply_34 := q.slope_lattice_derivation o
  have h_jacket_instance := q.construct_jacket_instance o
  have h_q_w_applied := q.h_weight_limit o
  have h_param_9 := q.count o h_q_w_applied
  have constants_val := q.constants o
  have height_compat_ext := q.restrict o
  have q_applied_at_o := q.valuation_property o
  have q_apply_3 := q.k_data_bundle o
  have h_val := q.poly_mem_under_val o
  have diagonal_result := q.diagonal o q_apply_3 h_val (q.opaque_implication_from_three_hypotheses o)
  have h_contra := q.contra o
  have h_sub_prop := q.sub_prop o h_minkowski h_positive h_q_apply_34 h_jacket_instance h_param_9 constants_val height_compat_ext q_applied_at_o diagonal_result h_contra
  have q_applied_12 := q.h_frame_3 o q_fields transformed_tuple_2
  have q_degree_bound := q.valuation_bound_main_statement_holds o q_fields transformed_tuple_2
  have aux_mvpoly_construction_2 := q.auxiliary_mvpoly_construction o q_fields
  have h_composed := q.multi_valuation_chain o q_applied_at_o h_sub_prop q_applied_12 q_degree_bound aux_mvpoly_construction_2
  have h_frame := q.toFrame o h_composed
  ⟨h_sub_prop, h_frame⟩

end ideal_saturation_main_theorems.K
