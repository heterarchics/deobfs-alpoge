import Proofs.roots_unity_height_bound
import Proofs.cardinality_height_bounds

namespace matrix_quadratic_forms_2

open Finset multivariable_power_series_bounds

def auxiliary_nat_function_g_N_def (g N : ℕ) : ℕ := auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (complexity_bound_gN g N) 8 (4 * (g + 1)) (4 ^ g))

def auxiliary_nat_function_t_def (t : ℕ) : ℕ := tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2

def auxiliary_factorial_power (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def auxiliary_double_sum_factorial_def (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * def_factorial_power_bound g
  let d := factorial_bound_gkn g k N
  secondary_bound_formula e N d (effective_bound_formula g k N d)).factorial

def auxiliary_double_sum_power_def (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * def_factorial_power_bound g
  let d := factorial_bound_gkn g k N
  let n := effective_bound_formula g k N d
  (2 * 3 ^ tertiary_bound_formula g d n (auxiliary_nat_function_g_N_def g N) (∑ m ∈ range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def blowup_square_main_step (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (auxiliary_nat_function_t_def (G + x.1 + auxiliary_double_sum_factorial_def e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (auxiliary_double_sum_power_def e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def iterated_pair_second_component (g d : ℕ) : ℕ :=
  let G := 8 * g * auxiliary_factorial_power (g + d)
  ((blowup_square_main_step e C G)^[G + 1] (1, 1)).2

def main_growth_claim_statement : Prop :=
  ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → ∀ g d, bounded_torsion_points_matrix_quadratic_forms_2 g d (iterated_pair_second_component e C g d)

end matrix_quadratic_forms_2
