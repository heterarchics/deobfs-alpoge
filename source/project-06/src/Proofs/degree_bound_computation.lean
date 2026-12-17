import Proofs.root_height_descent
import Proofs.house_norm_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.D

def combined_bound_a_N (a N : ℕ) : ℕ := (degree_bound_formula_root_height_bounds_3_3 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def poly_bound_64_times_pow8 (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def poly_bound_pow24_a (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def poly_bound_pow24_b (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def sum_of_two_pow24_bounds (a N : ℕ) : ℕ := poly_bound_pow24_a a N + poly_bound_pow24_b a N
def poly_bound_pow16 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def main_bound_function (B : ℕ → ℕ) (a N : ℕ) : ℕ := combined_degree_parameter combined_bound_a_N poly_bound_64_times_pow8 sum_of_two_pow24_bounds poly_bound_pow16 B a N

end bounded_height_framework.algebraic_number_theory_minkowski
