import Proofs.transcendence_hypotheses_bundle
import Proofs.scheme_valuation_conclusion
import Proofs.dual_height_valuation_bound
import Proofs.diophantine_approx_main
import Proofs.local_to_global_implies
import Proofs.valuation_approximation_implication
import Proofs.bounded_symbol_existence
import Proofs.valuation_matrix_transcendence
import Proofs.minimal_prime_valuation
import Proofs.valuation_system_growth
import Proofs.scheme_property_conclusion

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds reduced_basis_valuation

structure valuation_subring_axioms : Prop where
  master_hypothesis_implies_countable_compactness : main_implication_chain_transcendence_main_implications
  first_implication_result : master_bundle_implies_model_theory_axioms
  second_implication_main_result : second_implication_transcendence_main_implications
  local_ring_membership_condition_holds_valuation_implication_chain_3 : prop_c_alias_implication
  final_conclusion_chain_holds_height_bound_roth_theorem : mv_poly_degree_monotonicity
  implication_chain_b_transcendence_main_implications_2 : iterate_sequence_computability
  main_result_height_properties : implication_height_properties
  lattice_reduction_axioms_imply_adjoin_top_point_exists : arith_definability_transfer
  main_result_transcendence_main_implications : implication_chain_e_transcendence_main_implications
  prop_implication_chain_f_holds_transcendence_main_implications : implication_chain_f_transcendence_main_implications_2
  implication_chain_g_holds_transcendence_main_implications_3 : implication_chain_g_transcendence_main_implications_2
  main_result_prop_imp_chain_h : prop_imp_chain_h_transcendence_main_implications
  main_result_imp_chain_i : braid_monodromy_implication_chain
  main_conjecture_1_integral_dependence : main_conjecture_1_prop
  height_inequality_implies_approximation_transcendence_main_implications_3 : main_conjecture_2_prop
  main_conjecture_3 : main_conjecture_3_prop
  bounded_approximation_to_existence : flat_prop_bounded_approx_implies_main_existence
  main_conjecture_5_instance : main_conjecture_5_implication
  main_conjecture_6_holds : main_conjecture_6_implication
  main_conjecture_seven_holds : main_conjecture_7_implication
  instance_transcendence_main_implications_2 : statement_d_alias
  finite_set_valuation_implies_multiplicative_all_subfields : statement_e_implies_f
  valuation_properties_imply_log_valuations : statement_e_implies_f_implies_g_valuation_norm_height_bounds
  main_implication_chain_1_holds_transcendence_main_implications : main_implication_chain_1_prop
  main_implication_chain_two_transcendence_main_implications : main_implication_chain_2_prop
  adelic_height_bound_condition_transcendence_main_implications : main_implication_chain_3_prop
  property_implies_height_bound : log_height_coefficient
  prop_implication_chain_a_holds : implication_chain_b_valuation_norm_height_bounds
  implies_main_structure_to_generic_point : cone_lift_transfer_2
  namespace_alias : lift_preserves_property_d_prop
  main_result_two_transcendence_main_implications : main_theorem_statement_transcendence_main_implications
  lattice_height_frame_properties : theorem_with_aux_conclusion
  main_result_transcendence_degree_bound : theorem_with_aux_conclusion_2
  main_theorem_four_hypotheses : theorem_with_four_hypotheses
  five_hypothesis_theorem_established : theorem_with_five_hypotheses
  prop_implies_instance_transcendence_main_implications : theorem_yielding_interpolation_condition
  theorem_yielding_defining_structure : theorem_yielding_defining_structure_2
  instance_transcendence_main_implications_4 : theorem_yielding_extended_structure
  quasi_module_structure_from_hypotheses : theorem_yielding_quasi_module
  conjunction_of_eight_props_instantiation : nine_prop_implication_chain
  conjunction_of_four_props : four_prop_implication_chain_transcendence_main_implications
  opaque_main_transfer_properties_instance : degree_injection_augmented_domain_implies_transfer
  valuation_extension_implication_chain : cond_a_implies_b_d_e
  instance_transcendence_main_implications_5 : uniform_bound_from_transfer_and_lift
  degree_injection_implies_range_finiteness : range_finiteness_from_injection_and_domain
  lift_spec_morphism : lift_from_setup_hypotheses
  statement_d_implies_f_implies_h_unconditional : matrix_norm_and_weighted_sum_from_valuations
  derivation_of : mapped_vector_sum_from_valuations
  main_result_43 : triple_mapped_vector_sum_from_valuations
  main_implication_to_frame_data_existence_transcendence_main_implications_2 : main_implication_to_frame_data_existence_transcendence_main_implications_3
  main_implication_to_multivariate_bound : main_implication_to_multivariate_polynomial_frame_bound
  type_instance_transcendence_main_implications : main_implication_to_combined_volume_place_bound
  intermediate_result_2_proof : trivial_instances
  implication_prop_b_asserted : degree_bounded_extension_from_main_hypotheses
  main_result_direct_propositional_equivalence : bounded_degree_factorial_divisor
  double_implication_theorem : finite_place_support_from_double_implication
  triple_implication_prop_theorem : triple_to_quadruple_implication
  computable_function_implication : computable_function_property_implication
  main_result_116 : derivative_approx_to_injective_approx_implication
  implication_chain_proposition_transcendence_main_implications : field_ext_to_algebraic_approx_implication
  implication_chain_b_transcendence_main_implications_3 : schwarz_lemma_step
  secondary_main_theorem_transcendence_main_implications : polynomial_integral_bounds
  prop_implication_chain_d_holds : long_chain_to_extension_height_implication
  main_theorem_24 : eight_hypothesis_to_perturbation_implication
  implies_opaque_prop_chain_f : implication_chain_f_transcendence_main_implications_3
  implication_chain_g_holds_transcendence_main_implications_2 : implication_chain_g_transcendence_main_implications_3
  implication_chain_h_opaque : implication_chain_h_transcendence_main_implications
  opaque_prop_implication_chain_i : implication_chain_i_transcendence_main_implications
  secondary_conclusion_transcendence_main_implications : implication_chain_j_transcendence_main_implications
  final_implication_chain_result_transcendence_main_implications : implication_chain_k_transcendence_main_implications
  main_result_40 : implication_chain_l_transcendence_main_implications
  unconditional_prop_implication_chain : implication_chain_m_transcendence_main_implications
  implication_chain_n_holds : five_hypothesis_implication_chain_n
  implication_chain_o_result : eight_hypothesis_implication_chain_o
  main_result_45 : two_hypothesis_implication_chain_p
  conditional_implication_theorem : four_hypothesis_implication_chain_q
  conjunction_of_three_props_transcendence_main_implications : four_hypothesis_conjunction_triple

theorem valuation_subring_axioms.inject_extended_element (h : valuation_subring_axioms) (t : hypotheses) (o : valuation_frame_bundle) (u : definable_field_height_frame.Dual) : main_hypotheses_bundle_transcendence_main_implications :=
  have c := o.extended_scheme_structure_instance.def_X
  have a := o.extended_scheme_structure_instance.combined_axioms
  have p := o.place
  have ty := h.first_implication_result t
  have co := h.master_hypothesis_implies_countable_compactness t ty
  have ou := h.second_implication_main_result t ty co
  have cm := h.final_conclusion_chain_holds_height_bound_roth_theorem t co ou (h.local_ring_membership_condition_holds_valuation_implication_chain_3 t ty ou)
  have pointwise_eq_of_set_family := h.implication_chain_b_transcendence_main_implications_2 t co cm
  have pointwise_sum_lift := h.main_result_height_properties t
  have li := h.lattice_reduction_axioms_imply_adjoin_top_point_exists t ty pointwise_sum_lift co cm pointwise_eq_of_set_family
  have al := h.main_result_transcendence_main_implications t pointwise_sum_lift cm
  have relation_monotone_zero_level := h.prop_implication_chain_f_holds_transcendence_main_implications ty pointwise_sum_lift al
  have tr := h.implication_chain_g_holds_transcendence_main_implications_3 t relation_monotone_zero_level
  have pd := h.main_result_two_transcendence_main_implications c
  have instance_schmidt_bass_valuation_theory_3 := h.lattice_height_frame_properties c pd
  have sum_of_coefficients := h.main_result_transcendence_degree_bound c pd
  have proj_omega_action := h.main_theorem_four_hypotheses c relation_monotone_zero_level tr
  have re := h.five_hypothesis_theorem_established c pd sum_of_coefficients proj_omega_action
  have nat_literal_bound := h.prop_implies_instance_transcendence_main_implications c pd proj_omega_action
  have kl := h.instance_transcendence_main_implications_4 c relation_monotone_zero_level tr pd instance_schmidt_bass_valuation_theory_3 sum_of_coefficients nat_literal_bound (h.theorem_yielding_defining_structure relation_monotone_zero_level tr pd sum_of_coefficients proj_omega_action re)
  have component_2 := h.instance_transcendence_main_implications_2 relation_monotone_zero_level tr
  have deg_lex_monomial_order := h.finite_set_valuation_implies_multiplicative_all_subfields component_2
  have ce := h.main_conjecture_1_integral_dependence t pointwise_sum_lift
  have cartan_element_bracket_action := h.main_conjecture_5_instance t cm
  have value_group_s := matrix_step_function_data_structure.valuation_lift_implies_adelic_height o.val.entropy_admissibility_2 p
  have pb := h.main_implication_chain_1_holds_transcendence_main_implications (binary_tree.three_hypotheses_imply_opaque_result a u binary_tree.finite_set_valuation_properties_valuation_norm_height_bounds_2 o.term.local_existence_main)
    (binary_tree.lift_preserves_integral_consequence (binary_tree.valuation_triple_implication o.extended_scheme_structure_instance.alg_val_extension o.val.affine_ratio_map o.val.poly) binary_tree.fraction_ring_valuation_separation_valuation_norm_height_bounds_3) ce
  have de := h.main_conjecture_seven_holds t ty pointwise_sum_lift cm pointwise_eq_of_set_family ce (h.main_conjecture_3 c a ce) h.bounded_approximation_to_existence cartan_element_bracket_action
    (h.main_conjecture_6_holds t ty li ce pb (h.height_inequality_implies_approximation_transcendence_main_implications_3 c a ce) cartan_element_bracket_action)
  have recursive_sequence_def := h.prop_implication_chain_a_holds p (matrix_step_function_data_structure.base_and_condition_implies_reduction p value_group_s) relation_monotone_zero_level tr (h.main_result_imp_chain_i t pointwise_sum_lift li al relation_monotone_zero_level tr) (h.property_implies_height_bound p value_group_s)
  ⟨relation_monotone_zero_level, tr, h.main_result_prop_imp_chain_h t pointwise_sum_lift li al relation_monotone_zero_level, pd, instance_schmidt_bass_valuation_theory_3, sum_of_coefficients, proj_omega_action, kl, h.conjunction_of_eight_props_instantiation c relation_monotone_zero_level tr pd instance_schmidt_bass_valuation_theory_3 sum_of_coefficients kl (h.quasi_module_structure_from_hypotheses c relation_monotone_zero_level tr pd instance_schmidt_bass_valuation_theory_3 re nat_literal_bound kl),
    h.conjunction_of_four_props relation_monotone_zero_level tr proj_omega_action, component_2, deg_lex_monomial_order, h.valuation_properties_imply_log_valuations component_2 deg_lex_monomial_order, recursive_sequence_def, h.implies_main_structure_to_generic_point p (binary_tree.single_hypothesis_implication_b p) component_2 recursive_sequence_def,
    h.namespace_alias a p value_group_s relation_monotone_zero_level tr component_2 (h.adelic_height_bound_condition_transcendence_main_implications p al relation_monotone_zero_level tr de ce (h.main_implication_chain_two_transcendence_main_implications p value_group_s ce)) recursive_sequence_def⟩

open matrix_step_function_data_structure in
theorem valuation_subring_axioms.local_form_existence (h : valuation_subring_axioms) (o : valuation_frame_bundle) (n : main_hypotheses_bundle_transcendence_main_implications) (l : Loc.hypotheses) (f : main_conjecture_statement_scheme_height_bounds_2) :
    existence_good_frame_and_approximation ∧ main_arithmetic_geometry_results.combined_volume_place_bound :=
  have c := o.extended_scheme_structure_instance.def_X
  have wo := h.opaque_main_transfer_properties_instance o n
  have reflection_fixes_v := h.valuation_extension_implication_chain o n
  have en := h.degree_injection_implies_range_finiteness o n
  have li := h.lift_spec_morphism o
  have mm := h.statement_d_implies_f_implies_h_unconditional n.alg n.mon
  have st := h.main_implication_to_frame_data_existence_transcendence_main_implications_2 o n wo reflection_fixes_v (h.instance_transcendence_main_implications_5 o n wo li) en li mm.1 mm.2
  ⟨h.conditional_implication_theorem (h.main_result_45 l) (to_fin_n o.term o.lift_to_QD (main_result_93 c o.val.index_indicator)
      (prop_a1_main_theorem o.term (master_properties_imply_boundedness_under_galois o.term)) (prop_a11_holds c o.val.index_indicator o.term.row_at_label)) st
      (h.main_implication_to_multivariate_bound o n (Loc.local_implies_global l) f wo reflection_fixes_v en li (h.derivation_of n.alg n.mon n.trop mm.1 mm.2)),
    h.type_instance_transcendence_main_implications o n (Loc.local_implies_global l).2.1 (main_arithmetic_geometry_results.main_result_main_arithmetic_geometry_results o.extended_scheme_structure_instance o.exact_transcendence_degree_integrality) (main_arithmetic_geometry_results.witt_cross_product c) (main_arithmetic_geometry_results.index l) wo reflection_fixes_v en li
      (h.main_result_43 n.alg n.mon n.trop mm.1 mm.2) st⟩

open main_approximation_theorem in
theorem valuation_subring_axioms.valuation_subring_triple_property (h : valuation_subring_axioms) (g : diophantine_approximation_main_3.cone_hypotheses) (sp : ultraproduct_transfer_framework.entropy_admissibility) (s : full_equivalence_data.formally_smooth_derivation_equiv) (f : finiteness_and_characterization_property)
    (pl : bounded_degree_bivariate_factorization) (d : bounded_height_derivative_approximation) (a : existence_good_frame_and_approximation) (mv : main_arithmetic_geometry_results.combined_volume_place_bound) :
    reduction_axioms ∧ computable_linear_bound_exists ∧ computable_prime_sum_bound_exists :=
  have p := g.place
  have v := g.val
  have k := g.frame_extension
  have m := opaque_hypothesis_implies_conclusion p
  have sl := h.implication_prop_b_asserted p
  have mul_e2_eq_self := h.double_implication_theorem p sl
  have pi := h.secondary_main_theorem_transcendence_main_implications v k.form k.eq
  have lo := h.secondary_conclusion_transcendence_main_implications g (h.opaque_prop_implication_chain_i g)
  have proper_subgroup_existence := (diophantine_approximation_main_3.done g).1
  have ce := h.main_theorem_24 p v k.form
    (height_bound_conditional_main_approximation_theorem_3 v m.pole (galois_transfer_main_proof p v (galois_invariance_main_result v)) (finiteness_conditional_main_approximation_theorem_3 v k.form) (integrality_closure_properties p g.rat))
    (basic_perturbation_from_hypotheses p k.form (valuation_subring_implication_holds_main_approximation_theorem v) (main_result_23 v (galois_invariance_main_result v)) (wronskian_decay_from_box_twist_condition v) (main_approximation_under_valuation_hypothesis v))
    (matrix_perturbation_from_hypotheses v g.rat k.form (perturbation_stability_conditional_holds v)) (h.intermediate_result_2_proof p)
  have bound_n_H := h.implication_chain_h_opaque p k.form (h.implication_chain_b_transcendence_main_implications_3 (h.implication_chain_proposition_transcendence_main_implications p sl (h.main_result_116 d)) h.main_result_direct_propositional_equivalence m.coords)
    (h.implication_chain_g_holds_transcendence_main_implications_2 p m k.form (implies_main_statement p) (partial_sum_bound_holds p (divisor_height_bound_from_hypothesis p)) (h.triple_implication_prop_theorem p m mul_e2_eq_self)
      (h.prop_implication_chain_d_holds p k g.local_det_bound pi) (h.implies_opaque_prop_chain_f p m mul_e2_eq_self ce)) a
  h.conjunction_of_three_props_transcendence_main_implications f (filter_structure_shift_lift_convexity.done g.scheme_data_property g.def_X s)
    (h.main_result_40 g (Scheme.bounded_symbol_existence_scheme g.scheme_data_property g.def_X) proper_subgroup_existence (h.final_implication_chain_result_transcendence_main_implications g lo) pl bound_n_H)
    (h.implication_chain_o_result g proper_subgroup_existence (main_arithmetic_geometry_results.minimal_prime_valuation_bound_consequence g.scheme_data_property g.def_X s) pl mv (h.unconditional_prop_implication_chain g) (h.implication_chain_n_holds g sp pi lo))

end bounded_height_framework.algebraic_independence_bounding
