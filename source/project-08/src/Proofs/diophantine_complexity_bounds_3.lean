import Proofs.tower_exp_approximation
import Proofs.minkowski_degree_bounds
import Proofs.algebraic_height_house_bound_3
import Proofs.exponential_bound_expressions
import Proofs.power_bound_param_formulas

namespace bounded_height_framework.E
open height_bound_monomial_system

def e_base_sequence : ℕ → ℕ := triple_composition_bound pair_correlation_complexity.diagonal_complexity tower_double_exp_approximation_framework
def e_two_arg_function : ℕ → ℕ → ℕ := composite_bound_function_bounded_height_framework e_base_sequence combined_degree_bound_bounded_height_framework F.extended_degree_bound witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound witt_approximation_core.main_bound_power_sum_bounds
def kernel_sub : ℕ → ℕ := exponential_bound_bounded_height_framework e_two_arg_function

def e_convergence_prop : Prop := uniform_bound_holds_bounded_height_framework witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound witt_approximation_core.main_bound_power_sum_bounds

section
variable (hD : equidistribution_bound_property_approximation_framework pair_correlation_complexity.diagonal_complexity) (hP : function_satisfies_prime_property tower_double_exp_approximation_framework) (h₁ : combined_property_implication) (h₂ : property_transfer_via_composition_approximation_framework) (h₃ : diophantine_approximation_main_5) (hO : oracle_property combined_degree_bound_bounded_height_framework)
  (hF : number_field_generator_property F.extended_degree_bound) (hA : main_theorem_statement_height_bound_monomial_system_2) (hc : e_convergence_prop)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem e_bound_approximation_framework_2 (d n : ℕ) : diophantine_approximation_height_bounds.extended_graph_type d (1 / (n + 1)) (e_two_arg_function d n) :=
  composite_bound_main_result (main_combination_theorem_approximation_framework hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem e_bound_approximation_framework_3 (hN : diophantine_approximation_implication) (n : ℕ) : diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (kernel_sub n) :=
  hN n _ (e_bound_approximation_framework_2 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem e_computability_convergence (sigma_embedding_s_component : Computable pair_correlation_complexity.diagonal_complexity) (tower_height_base : computability_of_combined_function) (c_in_o : Computable combined_degree_bound_bounded_height_framework) (cF : Computable₂ F.extended_degree_bound)
    (cm : Computable witt_approximation_core.specialized_power_bound) (pair_eliminate : Computable witt_approximation_core.main_bound_power_sum_bounds) (hN : diophantine_approximation_implication) : diophantine_approximation_height_bounds.exists_computable_approximant_two_arg ∧ diophantine_approximation_height_bounds.effective_abc_conjecture :=
  have combined_param : Computable₂ e_two_arg_function := composite_bound_computable _ (tower_height_base.2 _ _ sigma_embedding_s_component tower_height_base.1) c_in_o cF cm pair_eliminate
  ⟨⟨e_two_arg_function, combined_param, e_bound_approximation_framework_2 hD hP h₁ h₂ h₃ hO hF hA hc⟩, kernel_sub, exponential_bound_computable combined_param, e_bound_approximation_framework_3 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end bounded_height_framework.E
