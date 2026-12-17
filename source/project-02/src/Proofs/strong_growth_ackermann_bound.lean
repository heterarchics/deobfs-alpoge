module
public import Proofs.iterated_property_transfer
public import Proofs.parametrized_height_bounds
public import Proofs.elimination_height_bounds

@[expose] public section

namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle recursive_height_bound_chain transcendence_height_bounds weighted_family

structure strong_growth_condition (G : ℕ → ℕ) : Prop where
  monomial_instance : boundary_divisor_structure G
  all : all_height_bounds_conjunction_algebraic_independence_bounding G
  tower_growth_bound_iteration : main_height_bound_conjecture_height_bound_implication_chain G
  height_upper_bound_holds : valuation_derivation_height_inequality G
  main_bounding_prop : main_bounding_property G
  product : matrix_word_data.existence_of_rho_teichmuller_lift_construction G fun _ => True
  next : iterative_reduction_property G
  trivial_field_data : Field.field_specialization_transfer G
  coeff_norm_nullstellensatz : coefficient_norm_nullstellensatz G
  h_height_growth : height_growth_inequalities G
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : system_height_bound_height_bound_implication_chain G
  degree_shift_sum : system_height_transfer G
  sum_of_heights_height_bounds_special_sets : parametrized_height_bounds.log_height_bounds_2 G
  lang : parametrized_height_bounds.height_bound_with_error_term_parametrized_height_bounds_2 G (shifted_bound_function_algebraic_independence_bounding G)

def shift_difference_property (G : ℕ → ℕ) : Prop := ∀ d, elimination_height_bounds.height_bound_condition_elimination_height_bounds d (fun n => G (n + d)) fun n => G (n + d)

structure full_growth_structure (G : ℕ → ℕ) : Prop where
  weak : strong_growth_condition G
  torsor_construction : modular_action_structure G
  adjoin : good_function_structure_probabilistic_independence_bounds G → lift_chain_structure (iterated_99_composition^[2] G) (rational_point_bound_property G)
  free : bounded_degree_inequality G fun _ => True
  pole : padic_matrix_existence G
  sub_fin_succ : hydra_growth_complexity_bounds G
  all : pairwise_property G
  tower_growth_bound_iteration : multivariate_height_bound_height_bounds_transfer G
  height_upper_bound_holds : pair_height_bound_height_bounds_transfer G
  val_ev_dominated_by_const : shift_difference_property G
  lang : parametrized_height_bounds.height_bound_with_additive_error G G
  main_result_height_bound_roth_theorem_6 : finite_solution_bound G
  exponential_bound_height_bound_roth_theorem : polynomial_root_preservation G
  iterated_g_twice : approximability_minpoly G
  transfer : valuation_lower_bound_approximation_derivation_extension G
  kernel : number_field_linear_dependence_bound G
  relative : algebraic_dependence_height_bound_height_bound_descent_and_lift G
  push : valuation_height_transfer G

def iterated_triple_composition_a (g : ℕ) : ℕ := ack 13 (g + 5)

def iterated_ackermann_composition : ℕ → ℕ := iterated_99_composition^[10] fun b => ack (4 * b + 21) (b + 5)

def main_implication_statement_height_bound_framework_3 : Prop := integral_closure_condition_integral_closure_valuation_correspondence.vanishing_on_nonbranch → ∀ G G', Lift G G' → multivariate_height_bound_height_bounds_transfer G → system_height_bound_height_bound_implication_chain G →
  system_height_transfer G → shift_difference_property G'
def def_convergent_sequence_a : Prop := good_function_structure_probabilistic_independence_bounds iterated_triple_composition_a ∧ Computable iterated_triple_composition_a ∧ lift_chain_structure iterated_triple_composition_a strong_growth_condition
def def_convergent_sequence_b : Prop := good_function_structure_probabilistic_independence_bounds iterated_ackermann_composition ∧ Computable iterated_ackermann_composition ∧ lift_chain_structure iterated_ackermann_composition full_growth_structure

end bounded_height_framework.V.height_bound_framework_2
