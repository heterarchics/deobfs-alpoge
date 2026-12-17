import Proofs.scaled_monomial_transform

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def cubic_degree_bound_bounded_height_framework (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def quintic_degree_bound_bounded_height_framework (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def mixed_degree_bound_bounded_height_framework (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def combined_degree_bound_bounded_height_framework (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k)
end bounded_height_framework
