import Proofs.pairing_recursive_bound
import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds bounded_height_framework.tower_data_probabilistic_independence_bounds

def block_size_bounds : Prop := ∀ B : ℕ → ℕ → ℕ, multi_type_ramsey_bound witt_vector_submodule_bounds B → ∀ d q t : ℕ, 3 ≤ q →
  height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (recursive_bound_step_height_bound_chain B d q t)

def polynomial_and_sum_bounds : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * iterated_function_qt q t ≤ 2 ^ (sum_d_q_helper d q t + 6) →
  pairing_index_formula d q t ^ 4 ≤ 2 ^ (4 * sum_d_q_helper d q t + 40)

def quadratic_form_bounds_2 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * iterated_function_qt q t ≤ 2 ^ (sum_d_q_helper d q t + 6) →
  pairing_index_formula d q t ^ 4 ≤ 2 ^ (4 * sum_d_q_helper d q t + 40) → equiv_structure 1 (sum_d_q_helper d q t) 100 (helper_triple_composition d q t) →
  equiv_structure 1 (4 * sum_d_q_helper d q t + 130) 160 (recursive_bound_step_height_bound_chain base_5ary_function d q t)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
