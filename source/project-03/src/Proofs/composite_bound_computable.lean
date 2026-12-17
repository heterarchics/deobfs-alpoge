module
public import Proofs.place_bound_determinant
public import Proofs.valuation_ideal_divisibility
public import Proofs.house_cofactor_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def composite_bound_definition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := complexity_parameter_height_and_lattice_definitions scaled_bound_N_q_d_t composite_bound_expression_height_and_lattice_definitions_3 factorial_bound_N_q_d_t_u

def five_arg_function_computable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => composite_bound_definition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
