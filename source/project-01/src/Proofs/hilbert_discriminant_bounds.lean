import Proofs.root_height_descent

namespace bounded_height_framework_2.diophantine_approximation_bounds.hilbert_bound_definitions

def hilbert_polynomial_base (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def discriminant_factor (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def degree_bound_expression_hilbert_bound_definitions (a N : ℕ) : ℕ := 16 * (hilbert_polynomial_base a N + 1) * (a * N + N + 2) ^ 4

def coefficient_bound_hilbert_bound_definitions (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def discriminant_composite (a N : ℕ) : ℕ := 2 * discriminant_factor a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + discriminant_factor a N + 3)

def auxiliary_expression_one (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (hilbert_polynomial_base a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def auxiliary_expression_2 (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * hilbert_polynomial_base a N * (N + 1))

def sum_of_expressions (a N : ℕ) : ℕ := discriminant_composite a N + auxiliary_expression_one a N

def main_bound_function (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  algebraic_number_theory_minkowski.combined_degree_parameter degree_bound_expression_hilbert_bound_definitions coefficient_bound_hilbert_bound_definitions sum_of_expressions auxiliary_expression_2 B a N

def final_bound_with_factorial (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * main_bound_function B a N * (main_bound_function B a N).factorial

def compute_bound_function (B : ℕ → ℕ) (δ : ℕ) : ℕ := algebraic_number_theory_minkowski.global_degree_parameter (main_bound_function B) δ

end bounded_height_framework_2.diophantine_approximation_bounds.hilbert_bound_definitions
