import Proofs.holomorphic_admissible_data
import Proofs.log_growth_polynomial_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

open growth_bounds_admissible_data in
theorem trivial_identity_assertion : implies_covering_map_analytic_foundations_3 := by
  intro sh mem_iterated_kernel_iff fl n X _ U hU
  obtain ⟨hQ, mv_poly_bounded, jacobian_eq, hchar⟩ := mem_iterated_kernel_iff n X U hU
  exact ⟨hQ, mv_poly_bounded, jacobian_eq, hchar, fun f hf h => inverse_holomorphic_on_open_set fl hU hf h, zero_function_is_admissible, alpha_function_is_admissible,
    fun B B' => bounded_add_closed, fun φ hφ => ⟨continuous_on_function_on_domain sh hU hφ, multivariate_polynomial_log_bound fl hU hφ⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
