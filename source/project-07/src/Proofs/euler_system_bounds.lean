import Proofs.probabilistic_sum_witt_bound
import Proofs.computable_power_bounds

namespace bounded_height_framework.E.witt_approximation_core

theorem euler_system_uniform_bound (h1 : universal_sum_bound) (h2 : sum_bound_implies_matrix_bound_power_sum_bounds) (h3 : specific_matrix_implies_polynomial_power_sum_bounds) (h4 : alg_closed_implies_el_weighted_degree_support) (h5 : local_prop) :
    uniform_bound_holds_bounded_height_framework Q_times_opaque_zero_le_J specialized_power_bound main_bound_power_sum_bounds := by
  intro l
  have hc : probabilistic_sum_bound 2 4 combined_param (specialized_power_bound l) l := h1 2 4 base_parameter_b geometric_decay_term_power_sum_bounds (by norm_num [base_parameter_b]) (by norm_num [base_parameter_b, geometric_decay_term_power_sum_bounds]) l
  exact h5 (combined_param + 2) (specialized_power_bound l) l _ (h3 combined_param (specialized_power_bound l) l (h2 2 3 combined_param (specialized_power_bound l) l hc)) (h4 _ _)

theorem euler_system_computable_solution (h1 : universal_sum_bound) (h2 : sum_bound_implies_matrix_bound_power_sum_bounds) (h3 : specific_matrix_implies_polynomial_power_sum_bounds) (h4 : alg_closed_implies_el_weighted_degree_support) (h5 : local_prop) : computable_solution_exists_bounded_height_framework :=
  ⟨Q_times_opaque_zero_le_J, specialized_power_bound, main_bound_power_sum_bounds, specialized_power_bound_computable, main_bound_is_computable, euler_system_uniform_bound h1 h2 h3 h4 h5⟩

end bounded_height_framework.E.witt_approximation_core
