import Proofs.place_height_bounds
import Proofs.valuation_bounds_ideals
import Proofs.house_bound_lagrange_interp
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
def five_argument_degree_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := total_degree_bound_polynomial_system_degree_bounds scaled_bound_N_q_d_t degree_bound_formula_witt_vector_filtration_2 factorial_bound_N_q_d_t_u

def five_arg_function_computable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => five_argument_degree_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
