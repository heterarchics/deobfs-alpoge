import Proofs.auxiliary_growth_bound
import Proofs.witt_poly_existence
import Proofs.shear_height_approximation
import Proofs.minkowski_degree_bounds
import Proofs.tower_function_bounds

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

def transformed_function_qt (q t : ℕ) : ℕ := s_q_t_bound (witt_approximation_core.shifted_composite_expr q) q t

def iterated_function_qt (q t : ℕ) : ℕ := witt_approximation_core.half_power_of_two q (transformed_function_qt q t)

def helper_composition_qt (q t : ℕ) : ℕ := witt_approximation_core.bound_l q (transformed_function_qt q t)

def helper_triple_composition (d q t : ℕ) : ℕ := bound_composed_g (witt_approximation_core.shifted_composite_expr q) (witt_approximation_core.half_power_of_two q) (witt_approximation_core.bound_l q) d q t

def helper_full_composition (d q t : ℕ) : ℕ :=
  nested_nat_function_composition combined_degree_bound_root_height_bounds_3 E.e_base_sequence block_size_eq (witt_approximation_core.shifted_composite_expr q) (witt_approximation_core.half_power_of_two q) (witt_approximation_core.bound_l q) d q t

def sum_d_q_helper (d q t : ℕ) : ℕ := d + q + transformed_function_qt q t

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
