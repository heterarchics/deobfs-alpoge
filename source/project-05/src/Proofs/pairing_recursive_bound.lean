import Proofs.function_composition_qt
import Proofs.ramsey_complexity_bounds
import Proofs.ramsey_density_complexity

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

def pairing_index_formula (d q t : ℕ) : ℕ := (q_t_bound q t ^ 2 + 10) * (d + 1) + iterated_function_qt q t + 1

def recursive_bound_step_height_bound_chain (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  param_M_m_formula combined_degree_bound_root_height_bounds_3 (witt_approximation_core.shifted_composite_expr q) (iterated_function_qt q t) d q t (B (pairing_index_formula d q t) (block_size_eq (helper_triple_composition d q t)))
    ((B (pairing_index_formula d q t) (block_size_eq (helper_triple_composition d q t)) + 1) * block_size_eq (helper_triple_composition d q t))

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
