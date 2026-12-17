import Proofs.diagonal_computability
import Proofs.coprime_log_height
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.E bounded_height_framework.height_bound_monomial_system

theorem main_result_from_hypotheses_primitive_recursive_computability (hH : coprime_log_identity) (hV : prime_ideal_valuation_characterization_primitive_recursive_computability_2) (hI : abs_norm_injective_on_height_one) (hN : conditional_coprime_log_inequality_prop) (hQ : exponential_bound_from_coprime_prop) : diophantine_approximation_implication :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem computable_triple_conclusion (hD : equidistribution_bound_property_approximation_framework pair_correlation_complexity.diagonal_complexity) (hP : function_satisfies_prime_property tower_double_exp_approximation_framework) (h₁ : combined_property_implication) (h₂ : property_transfer_via_composition_approximation_framework) (h₃ : diophantine_approximation_main_4)
    (hO : oracle_property combined_degree_bound_bounded_height_framework) (hF : height_bound_property_height_bound_monomial_system F.extended_degree_bound) (hA : main_theorem_statement_height_bound_monomial_system_2) (hc : e_convergence_prop)
    (scaled_witt_vector_evaluation : diagonal_complexity_computability) (xC : combined_function_computability) (cm : Computable witt_approximation_core.specialized_power_bound) (pair_eliminate : Computable witt_approximation_core.main_bound_power_sum_bounds)
    (hH : coprime_log_identity) (hV : prime_ideal_valuation_characterization_primitive_recursive_computability_2) (hI : abs_norm_injective_on_height_one) (hN : conditional_coprime_log_inequality_prop) (hQ : exponential_bound_from_coprime_prop) :
    diophantine_approximation_height_bounds.exists_computable_approximant_two_arg ∧ diophantine_approximation_height_bounds.effective_abc_conjecture ∧ diophantine_approximation_height_bounds.exists_computable_approximant_one_arg :=
  have h := e_computability_convergence hD hP h₁ h₂ h₃ hO hF hA hc scaled_witt_vector_evaluation xC (computability_of_combined_degree_bound_holds primrec2_pow_primitive_recursive_computability_2 primcodable_arithmetic_closure_proof)
    (computability_of_extended_degree_bound_holds primrec2_pow_primitive_recursive_computability_2 primcodable_arithmetic_closure_proof) cm pair_eliminate (main_result_from_hypotheses_primitive_recursive_computability hH hV hI hN hQ)
  ⟨h.1, h.2, main_result_implies_final h.1⟩

end bounded_height_framework.E.weak_weight_structure
