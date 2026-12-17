import Proofs.height_lattice_defs

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def complexity_bound_exp (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def poly_growth_condition : Prop := simplified_orthogonal_constant_pair complexity_bound_exp fun n => 4 ^ n * (n + 1) ^ 2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
