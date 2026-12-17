import Proofs.primitive_recursive_bounds
import Proofs.abc_inequality_bounds
import Proofs.factorial_growth_bound
import Proofs.power_divisor_bound
import Proofs.fibonacci_radical_bounds

namespace bounded_height_framework.recursive_bound_theorems.diophantine_approximation

open diophantine_approximation_height_bounds valuation_height_bounds_4.polynomial_bound_primitive_recursive

theorem diophantine_approximation_from_rate {K : ℕ → ℕ} (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) : combined_hypothesis_polynomial_bound_primitive_recursive K :=
  uniform_bound_family factorial_growth_bound divisor_bound_5_condition_holds divisor_power_bound_instance hK

theorem specific_diophantine_approximation : combined_hypothesis_polynomial_bound_primitive_recursive solution_encoding_type.helper_fn_n :=
  diophantine_approximation_from_rate solution_encoding_type.bound_1_over_n_plus_1

end bounded_height_framework.recursive_bound_theorems.diophantine_approximation
