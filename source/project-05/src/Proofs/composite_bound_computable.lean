module
public import Proofs.place_bound_determinant
public import Proofs.valuation_ideal_divisibility
public import Proofs.house_cofactor_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def kappa28_eq_reference : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23_eq_reference scaled_bound_N_q_d_t kappa26_eq_reference kappa27_eq_reference

def five_arg_function_computable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28_eq_reference p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
