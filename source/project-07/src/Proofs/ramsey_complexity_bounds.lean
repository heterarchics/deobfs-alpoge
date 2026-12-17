import Proofs.derived_bound_polynomial_property
import Proofs.power_bound_param_formulas
import Proofs.minkowski_degree_bounds
import Proofs.bounded_height_computation
import Proofs.algebraic_height_house_bound_3

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E height_bound_monomial_system

def tower_exponent_fn (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def bounding_function_f (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (tower_exponent_fn a k) + 1) * tower_exponent_fn a k

def aux_func_b (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def base_5ary_function : ℕ → ℕ → ℕ := aux_func_b (bounding_function_f scale_params.auxiliary_bound_definition)

def degree_threshold_bound (d t : ℕ) : ℕ := max ((17 + 3 * rank_bound_height_bound_monomial_system d t ^ 2) * d) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) + 1)

def size (d t : ℕ) : ℕ := combined_degree_bound_bounded_height_framework (auxiliary_bound_computation witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound witt_approximation_core.main_bound_power_sum_bounds d t)

def complexity_bound_with_B (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  linear_factor_bound_expression_positivity F.extended_degree_bound d t (B (degree_threshold_bound d t) (size d t)) ((B (degree_threshold_bound d t) (size d t) + 1) * size d t)

def specialized_function (d t : ℕ) : ℕ := complexity_bound_with_B base_5ary_function d t

end bounded_height_framework.tower_data_probabilistic_independence_bounds
