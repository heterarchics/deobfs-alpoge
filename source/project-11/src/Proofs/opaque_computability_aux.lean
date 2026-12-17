import Proofs.iterated_partial_derivative
import Proofs.chain_rule_dual_basis
import Proofs.padic_norm_log_properties
import Proofs.log_height_poly_bound
import Proofs.exponential_growth_bounds
import Proofs.iterated_sequence_growth
import Proofs.chain_indicator_evaluation
import Proofs.diophantine_approximation_3
import Proofs.evaluation_vanishing_bound
import Proofs.aeval_cast_exp_bound
import Proofs.exponential_growth_bound
import Proofs.iterated_power_tower_bounds
import Proofs.iterate_growth_bounds
import Proofs.tower_bound_speed_implication
import Proofs.tower_bound_inequality
import Proofs.variable_divisibility_padic
import Proofs.poly_eval_linear_comb
import Proofs.iterated_power_tower_bounds_2
import Proofs.power_tower_bounds
import Proofs.iterated_tower_bounds
import Proofs.prime_discriminant_valuation
import Proofs.finite_place_integrality
import Proofs.linearization_evaluation
import Proofs.nilpotent_product_identity
import Proofs.bounded_integer_combination
import Proofs.resultant_height_bounds_2
import Proofs.bilinear_form_approximation
import Proofs.dual_number_monomial_prod
import Proofs.vandermonde_coefficients
import Proofs.weight_growth_lift_bounds
import Proofs.telescoping_bound
import Proofs.lagrange_interpolation_separable
import Proofs.algebraic_integer_sub_property
import Proofs.nonarchimedean_integral_poly
import Proofs.nonarchimedean_abs_bounds
import Proofs.malle_conjecture_counting
import Proofs.padic_namespace_assembly
import Proofs.number_field_generator_bound
import Proofs.minpoly_coefficient_bound
import Proofs.padic_height_decomposition
import Proofs.factorization_log_valuation
import Proofs.finite_place_evaluation
import Proofs.finite_places_bijection

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def auxiliary_nat_function_definition (g : ℕ) : ℕ := diophantine_approximation_height_bounds.sub_fin_succ 6 ((g + 2) ^ 27)

theorem opaque_function_is_primitive_recursive (h : ℕ) : Primrec (diophantine_approximation_height_bounds.sub_fin_succ h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact bounded_model_framework.primrec_two_pow_density_counting_properties.comp (Primrec.const 2) ih

theorem computability_of_auxiliary_nat_function : Computable auxiliary_nat_function_definition :=
  ((opaque_function_is_primitive_recursive 6).comp (bounded_model_framework.primrec_two_pow_density_counting_properties.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem opaque_proposition_holds_variable_elimination_step_group : witt_vector_height_assembly.hensel_lift_transcendence.submatrix_preservation_hensel_lift_transcendence_2 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open vandermonde_main_results in
theorem extract_state (f_is_additive : polynomial_l1_norm_height) : main_hypotheses_bundle_variable_elimination_step_group :=
  ⟨f_is_additive, seminorm_approximation_pairings.finite_places_bijection.main_result_finite_places_bijection, seminorm_approximation_pairings.weighted_family.finite_place_bundle,
    valuation_radical_condition.bounded_aeval_valuation_prop_main, valuation_radical_condition.main_theorem_10,
    minimal_poly_height_bounds.number_field_generator_bound_main_theorem_statement_implication_group, minimal_poly_height_bounds.minimal_poly_coefficient_bound_conclusion,
    minimal_poly_height_bounds.main_theorem_statement_implication seminorm_approximation_pairings.finite_places_bijection.main_result_finite_places_bijection seminorm_approximation_pairings.modular_forms_eisenstein_galois.main_result_5
      minimal_poly_height_bounds.p_adic_namespace_assembly,
    ⟨universal_bounded_av_holds, vandermonde_main_theorem, restatement_of_main_property, alias_of_prod_X_eq_monomial, telescoping_bound_corollary, integer_combination_bound_result,
      nonarchimedean_norm_sum_lower_bound_ref, rational_separable_interpolation_vandermonde_main_results, sub_property_instance, hilbert_irreducibility_package, alias_linearization_module_main, speed_condition_lift_dual_bound,
      main_result_assembled_vandermonde_main_results, as_term⟩,
    opaque_proposition_holds_variable_elimination_step_group⟩

theorem seq_elem : hypotheses_bundle_dual_number_product_coefficients :=
  ⟨variable_elimination_step_variable_elimination_step_group_2, main_result_13, main_theorem_13, log_height_bound_for_polynomial_evaluation_variable_elimination_step_group, main_result_17, main_result_via_implication_prop_a, main_result_28,
    main_2, main_result_29, main_result_module_variable_elimination_step_group, cluster_implication_instance, count_implication, main_iteration_result,
    speed_implication_holds, tower_bound_exported, integral_implication, alias_sum_fibering_by_index_map, minimal_cardinality_implication_conclusion,
    witt_vector_main_result_variable_elimination_step_group, main_theorem⟩

theorem opaque_implication_from_hypothesis (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) : dichotomy_with_embedding :=
  main_result_via_implication_prop_a variable_elimination_step_variable_elimination_step_group_2 (main_result_17 main_result_13
    (main_theorem_13 seminorm_approximation_pairings.finite_places_bijection.main_result_finite_places_bijection) opaque_proposition_holds_variable_elimination_step_group log_height_bound_for_polynomial_evaluation_variable_elimination_step_group normalized_weyl_element)

theorem auxiliary_function_satisfies_opaque_predicate (f_is_additive : polynomial_l1_norm_height) (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) :
    minimal_poly_height_bounds.good_function_properties auxiliary_nat_function_definition :=
  main_theorem_conclusion_variable_elimination_step_group (extract_state f_is_additive) seq_elem normalized_weyl_element

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
