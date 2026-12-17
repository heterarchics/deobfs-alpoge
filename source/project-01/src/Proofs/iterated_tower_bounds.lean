module
public import Proofs.size_growth_bound
public import Proofs.bounded_poly_mobius_data

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure

def six_d_times_factorial_sq (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def six_d_factorial_sq_plus_one_pow_d (d : ℕ) : ℕ := (six_d_times_factorial_sq d + 1) ^ d

def combined_bound_d (d : ℕ) : ℕ := 2 * (d + 2 * six_d_times_factorial_sq d + 2 * d + d * d + 1 + 3 * six_d_factorial_sq_plus_one_pow_d d)

def tower_bound_b (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * combined_bound_d b + six_d_factorial_sq_plus_one_pow_d b) + combined_bound_d b + six_d_factorial_sq_plus_one_pow_d b + 2 * b

def is_scalar_tower_map : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ is_scalar_tower_map k

def shifted_tetration (b : ℕ) : ℕ := is_scalar_tower_map (b + 16)

def g_function_sum (sum_lo_sq_times : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (sum_lo_sq_times (tower_bound_b i) + shifted_tetration i + 100 * (i + 1) ^ 5)

def ackermann_step (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => geometric_bound_sequence (G b) (2 * ackermann_step G geometric_bound_sequence s (G^[4] b)) + 4 * ackermann_step G geometric_bound_sequence s (G^[4] b) + 2 * G (G b)

def ackermann_diagonal (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := ackermann_step G geometric_bound_sequence d (d + 2 * n + 5)

def composed_ackermann (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  ackermann_diagonal (g_function_sum sum_lo_sq_times) (fun b m => 2 * bounded_height_framework_2.height_bound_implications.bounded_model_framework.scaled_bound_bounded_model_framework_2 tower_bound_b geometric_bound_sequence b m) d n

open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 in
def main_universal_statement : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    step_down_property G → height_bound_property_algebraic_height_bounds_5_2 G → log_height_bound_property_algebraic_height_bounds_5 G → galois_descent_property_algebraic_height_bounds_5 G → auxiliary_height_bound_multivariable d G geometric_bound_sequence → finite_place_bounds → galois_invariance_of_value →
    ∀ n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (ackermann_diagonal G geometric_bound_sequence d n)

def good_bound_structure_ackermann_iterate_bounds_3 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure
