import Proofs.witt_vector_height_bounds
import Proofs.witt_matrix_existence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.witt_approximation_core

def iterated_growth_bound_composition (B : ℕ → ℕ) : ℕ → ℕ := explicit_growth_bound (E.squared_polynomial_bound (E.scaled_f_bound_defined_via_tower_height B))

def parametrized_bound_via_composite_expressions (B : ℕ → ℕ) (q n : ℕ) : ℕ := auxiliary_polynomial_bound_expression B (shifted_composite_expr q) (half_power_of_two q) (bound_l q) q n

def specialized_sequence_value (B : ℕ → ℕ) (n : ℕ) : ℕ := parametrized_bound_via_composite_expressions (iterated_growth_bound_composition B) 3 (n + 1)

def nat_computability : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * specialized_sequence_value B n * (specialized_sequence_value B n).factorial

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
