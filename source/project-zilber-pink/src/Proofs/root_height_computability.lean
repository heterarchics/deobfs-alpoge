import Proofs.padic_nonvanishing_lift
import Proofs.diophantine_composition
import Proofs.graded_polynomial_condition
import Proofs.sum_rearrangement_nonvanishing
import Proofs.linear_diff_operator
import Proofs.root_height_bounds
import Proofs.bivariate_coeff_encoding
import Proofs.house_function_properties
import Proofs.infinite_place_shift_bound
import Proofs.witt_vector_norm_filtration
import Proofs.computable_height_bounds
import Proofs.computability_main
import Proofs.monic_form_height
import Proofs.bounded_height_growth
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound

namespace bounded_height_framework.D
open E

theorem p_adic_criterion_hypothesis_root_height_bounds_3_3 : p_adic_criterion_hypothesis_root_height_bounds_3_2 := nonvanishing_under_lift_implies_p_adic_criterion (nonvanishing_under_lift_from_homogeneous_polynomials auxiliary_weight_bounds_hold resultant_is_homogeneous_root_height_bounds_3)

def transformed_triple_function_via_composition (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combined_degree_bound_root_height_bounds_3 (combined_height_function (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) int_to_rat_coe) (combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) helper_nat_expression)
    (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bounds_3_3)

theorem transformed_preserves_property {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) : main_reduction_property_root_height_bounds_3 (transformed_triple_function_via_composition int_to_rat_coe) :=
  diophantine_composition_bound (cr_satisfies_property degree_bound_formula_satisfies_predicate) hq (fun h2 hr hs => main_growth_bound_root_height_bounds_3 h2 hr hs)
    (main_result_with_hypotheses_root_height_bounds_3 main_rank_conjecture_holds height_log_bound_holds_unconditionally rank_preservation_via_bounded_house irreducible_separability_statement_root_height_bounds_3_3 valuation_factor_preservation_result)

def second_transformed_triple_function_via_composition (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := galois_representation_data e_base_sequence combined_degree_bound_bounded_height_framework (transformed_triple_function_via_composition int_to_rat_coe)

theorem second_transformed_preserves_property {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) : minkowski_lower_bound_condition (second_transformed_triple_function_via_composition int_to_rat_coe) :=
  constructed_bound_satisfies finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation (transformed_preserves_property hq) p_adic_criterion_hypothesis_root_height_bounds_3_3 multi_ring_hom_criterion_proof

theorem root_height_bound_existence_from_triple_function {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) : existence_of_root_height_bound :=
  fun a N d => ⟨_, second_transformed_preserves_property hq a N d⟩

theorem base_sequence_computability : Computable e_base_sequence :=
  weak_weight_structure.alias_computability_combined_function.2 _ _ pair_correlation_complexity.fiber_card_bound_and_dim_bound weak_weight_structure.alias_computability_combined_function.1

def computability_preservation_statement : Prop := ∀ int_to_rat_coe : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => int_to_rat_coe q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => transformed_triple_function_via_composition int_to_rat_coe q.1 q.2.1 q.2.2)

theorem computability_preservation_under_transform {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) (hc : computability_preservation_statement)
    (h_computable : Computable (fun q : ℕ × ℕ × ℕ => int_to_rat_coe q.1 q.2.1 q.2.2)) : computable_root_height_bound :=
  computability_main_result computability_of_composed_bound_root_height_bounds_3 base_sequence_computability (weak_weight_structure.computability_of_combined_degree_bound_holds weak_weight_structure.primrec2_pow_primitive_recursive_computability_2 weak_weight_structure.primcodable_arithmetic_closure_proof) (hc int_to_rat_coe h_computable) finite_type_bound_property_for_base_sequence
    oracle_property_combined_degree_bound_relation (transformed_preserves_property hq) p_adic_criterion_hypothesis_root_height_bounds_3_3 multi_ring_hom_criterion_proof

theorem height_bound_exists_from_triple_function {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) : polynomial_height_bounds_4.height_bound_exists_polynomial_height_bounds_5 :=
  polynomial_height_bounds_4.height_bound_from_main (root_height_bound_existence_from_triple_function hq)

theorem effective_height_bound_from_triple_function {int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) (hc : computability_preservation_statement)
    (h_computable : Computable (fun q : ℕ × ℕ × ℕ => int_to_rat_coe q.1 q.2.1 q.2.2)) : polynomial_height_bounds_4.height_bound_effective :=
  polynomial_height_bounds_4.computable_root_height_bound_implies_effective (computability_preservation_under_transform hq hc h_computable)

end bounded_height_framework.D
