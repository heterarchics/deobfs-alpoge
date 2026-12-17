import Proofs.height_bound_explicit
import Proofs.height_bound_conjectures
import Proofs.property_bound
import Proofs.valuation_field_extension
import Proofs.exponential_power_bounds
import Proofs.cubic_polynomial_lattice_bound
import Proofs.tower_growth_bounds_2
import Proofs.integral_element_criterion
import Proofs.bounded_degree_representable
import Proofs.matrix_rank_height_bound
import Proofs.bounded_degree_finsupp
import Proofs.product_manifold_instance
import Proofs.coeff_natabs_bounds
import Proofs.integral_dependence_growth
import Proofs.restrict_degree_finite_dim
import Proofs.growth_transfer_definability
import Proofs.dual_derivations
import Proofs.derivation_kernel_uniqueness
import Proofs.derivation_logarithmic_rules
import Proofs.wronskian_dual_height_bound
import Proofs.integral_valuation_subring
import Proofs.derivation_integral_place
import Proofs.prime_localization_dvr
import Proofs.bad_place_height_formula
import Proofs.finite_place_height_bounds
import Proofs.eval2_compat_monic_poly
import Proofs.successor_property_hypotheses
import Proofs.tower_growth_iteration
import Proofs.derivative_height_bound
import Proofs.ball_containment_polynomials
import Proofs.height_bound_nullstellensatz
import Proofs.poly_coefficient_bounds
import Proofs.height_bound_witt_frames
import Proofs.integrality_growth_bounds
import Proofs.nonarchimedean_det_bound
import Proofs.height_sum_bound

namespace bounded_height_framework.number_field_height
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.entropy_method_data bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

structure full_solution_structure_height_bound_conjectures_and_lattice_reduction : Prop where
  traces : height_bound_main_2
  lintegral_tsum_ite_eq_change_of_vars : schanuel_height_main
  fields : number_field_height_bound
  next : prop_universal_simple_implication
  poly_sub_lift_rel : prop_universal_conditional_with_opaque_conclusion
  initial : initial_lattice_construction
  step : prop_universal_with_power_hypothesis_conclusion
  mono_degree_tower_prop : main_proposition_conjunction
  power_param : transfer_consequence
  normalized_weyl_element : polynomial_system_normalization_number_field_approximation_and_witt_vectors
  frames : implication_to_frame_existence

structure quotient_solution_structure : Prop where
  quot : conjecture_A
  gradient : conjecture_B
  exists_derivations_with_range_and_nonvanishing_conditions : conjecture_C_diophantine_approximation_framework_2
  field : conjecture_D
  dual : conjecture_E
  eval_sum_or_single : conjecture_F

open field_jacobian_criterion_main in
theorem general_bound_for_index_at_least_eight (a : ℕ) : field_jacobian_criterion_main.main_statement_part_three a (step_three a 9) :=
  theorem_chain_three_main_estimate degree_function_properties_hold growth_hierarchy_axioms_hold (finite_and_infinite_place_heights_imply_main_result (main_module_instance_assembly main_result_approximation_property) (bounded_approximation_implies_infinite_place_height_bound_number_field_height_approximation_2 bounded_approximation_secondary_result))
    (One.implication_chain_2_result auxiliary_decomposition_data_height_bound_specialization.witt_vector_ideal_instance One.coefficient_expansion_of_next_lead_hensel_lift_main_2_3 good_polynomial_existence jacobian_solvability_from_partial main_elimination_theorem_number_field_approximation_and_witt_vectors_2) a _ _
    (iterate_divisibility (i := 7) growth_hierarchy_axioms_hold)
    (one_instance_of_theorem_chain_two_height_bound_main_4 bounded_poly_closure_properties_holds growth_hierarchy_axioms_hold a _ _ (iterate_divisibility (i := 4) growth_hierarchy_axioms_hold)
      (quadruple_successor_cover_property (auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold) a height_bound_framework_2.recursive_height_bound_chain.extension_field_existence_2 integral_over_ideal.ideal_preservation_property_holds
        integral_over_ideal.valuation_transfer_property_main _ fun _ => le_rfl))
    (eventually_dominated_at_ambient_scheme_height_bound
    ⟨witt_vector_inductive_framework_to_main_bound, conjunction_of_three_properties_field_jacobian_criterion_main, base_to_prime_implication, implication_to_rational_bound, main_growth_property_exists, cone_module_product_expansion.prop_implication_to_parametrized_bound_valuation_main_implication_chain, parametrized_bound_main_result,
      main_implication_to_height_bound⟩ a _ fun _ => le_rfl)

theorem hilbert_nullstellensatz_instance : option_elimination_reduction.hilbert_nullstellensatz_statement :=
  option_elimination_reduction.main_result_87 option_elimination_reduction.noether_lemma_main_result option_elimination_reduction.coeff_eval_linear_map_prop

theorem full_implies_frames (t : full_solution_structure_height_bound_conjectures_and_lattice_reduction) : height_bound_conjunction_for_g :=
  have s := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  have rank := option_elimination_reduction.nullstellensatz_implies_uniform_fiber_transfer hilbert_nullstellensatz_instance
  t.frames degree_function_properties_hold growth_hierarchy_axioms_hold height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_3 s.height entropy_method_data.dual_extension_main_theorem.holds_iterative_lattice_bound (t.power_param adelic_transcendence_setup.weighted_family.nonarchimedean_determinant_bound_ultrafilter_discriminant_implication_chain)
    t.normalized_weyl_element parameter_inequality_for_approximation_holds fun a =>
    have finite_search_yields_rational_solution := growth_conditions_yield_transfer_and_definability a _ _ (iterate_divisibility (i := 0) (j := 4) growth_hierarchy_axioms_hold)
    have tower_growth_function_number_field_approximation_and_witt_vectors := (iterate_divisibility (a := a) (i := 9) (j := 10) growth_hierarchy_axioms_hold).1
    t.mono_degree_tower_prop degree_function_properties_hold t.initial entropy_method_data.dual_extension_main_theorem.auxiliary_sequence_bound_iterative_lattice_bound_2 a (step_three a 9) tower_growth_function_number_field_approximation_and_witt_vectors
      (t.step degree_function_properties_hold a _ tower_growth_function_number_field_approximation_and_witt_vectors
        (t.fields degree_function_properties_hold (option_elimination_reduction.lift_preserves_property_d_sieve_bilinear_intersection_axioms rank) (sub_equiv_mapped_inductive.option_elimination_reduction.product_manifold_instance rank)
          (t.traces (hilbert_bound_definitions.opaque_condition_a_conclusion bounded_approximation_secondary_result)) a _ _ (iterate_divisibility (i := 4) growth_hierarchy_axioms_hold)
          (t.lintegral_tsum_ite_eq_change_of_vars height_bound_framework_2.recursive_height_bound_chain.extension_field_existence_2 a _ _ (iterate_divisibility (i := 3) growth_hierarchy_axioms_hold) (successor_preserves_property s a s.height 2)
            (double_successor_property s a 1) (triple_successor_base_case s a) (successor_preserves_property s a s.inverse 2)
            (s.factor a _ _ (iterate_divisibility (i := 1) growth_hierarchy_axioms_hold) (successor_preserves_property s a s.root 0) (successor_preserves_property s a s.height 0)))
          (integral_dependence_from_growth (derivation_logarithmic_matrix.place_condition_main derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix derivation_logarithmic_matrix.derivation_valuation_bound_result_derivation_logarithmic_matrix derivation_logarithmic_matrix.integral_basis_existence_derivation_logarithmic_matrix
            derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2) derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 a _ _ (iterate_divisibility (i := 1) growth_hierarchy_axioms_hold)
            (algebraic_independence_bound_holds_number_field_approximation_and_witt_vectors option_elimination_reduction.noether_lemma_main_result size_bound_class.monic_polynomial_exists_from_mvp a _ _ (iterate_divisibility (i := 0) growth_hierarchy_axioms_hold)))
          finite_search_yields_rational_solution.1 finite_search_yields_rational_solution.2)
        (general_bound_for_index_at_least_eight a) (t.next algebraic_independence_bounding.dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps a _ _ (iterate_divisibility (i := 0) growth_hierarchy_axioms_hold)))
      (t.poly_sub_lift_rel a _ _ (iterate_divisibility (i := 2) growth_hierarchy_axioms_hold) (successor_preserves_property s a s.root 1) (double_successor_property s a 0))

theorem quotient_with_frames_implies (t : quotient_solution_structure) (frames : height_bound_conjunction_for_g) : hilbert_iris_conjunction :=
  have s := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  ⟨equal_sums_powers_main.property_implies_bound_result derivation_logarithmic_matrix.dual_exists_theorem derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 _
      (t.dual degree_function_properties_hold growth_hierarchy_axioms_hold height_bound_specialization.abstract_height_inequality_instance height_bound_specialization.bad_place_height_formula_main_result auxiliary_polynomial_vanishing_from_jacobian_lift s.kernel
        s.parameters main_result_instance_number_field_approximation_and_witt_vectors_3 transfer_number_field_approximation_and_witt_vectors_2 t.field t.quot frames),
    t.exists_derivations_with_range_and_nonvanishing_conditions degree_function_properties_hold growth_hierarchy_axioms_hold auxiliary_polynomial_vanishing_from_height_bound t.quot t.gradient
      (exponential_bound_holds_number_field_approximation_and_witt_vectors_3 hilbert_nullstellensatz_instance) frames, t.eval_sum_or_single degree_function_properties_hold t.quot frames⟩

end bounded_height_framework.number_field_height
