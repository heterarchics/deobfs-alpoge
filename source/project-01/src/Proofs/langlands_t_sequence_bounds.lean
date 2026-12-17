import Proofs.polynomial_vanishing_bound
import Proofs.algebraic_independence_dense
import Proofs.diophantine_approximation_conjecture
import Proofs.auxiliary_growth_bounds
import Proofs.height_integer_relations

namespace matrix_quadratic_forms_2

open schmidt_evertse_ferretti_toolkit elimination_height_bounds

def poly_d_explicit (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def bound_sum_length (B : ℕ) : ℕ := ((bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def threshold_g_N_d (g N d : ℕ) : ℕ := d * (coefficient_bound_g_n g N + poly_d_explicit d) + 1

def factorial_bound_g_N_d (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def composite_bound_g_N_d_c (g N d c : ℕ) : ℕ :=
  c + (1 + c) * vanishing_bound_threshold g N (1 + bound_sum_length (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def main_expression_g_N_d : ℕ := threshold_g_N_d g N d * (vanishing_bound_threshold g N ((List.range (d + 1)).map fun k =>
    extended_bound_e_g_n_r (e k) g N (threshold_g_N_d g N d)).sum ^ 2 + (d * auxiliary_nat_function_g_N_def g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (auxiliary_natural_number_bound g N (threshold_g_N_d g N d)) + 1)).map (C k)).sum).sum

def final_bound_matrix_quadratic_forms : ℕ := composite_bound_g_N_d_c g N d (main_expression_g_N_d e C g N d)

def combined_factorial_bound : ℕ := final_bound_matrix_quadratic_forms e C g N (factorial_bound_g_N_d g N d) + factorial_bound_g_N_d g N d

def main_existence_with_computability : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * def_factorial_power_bound g ≤ N →
    (4 ∣ N → (∀ k ≤ d, height_bound_condition_elimination_height_bounds k (e k) (C k)) → height_bound_with_discriminant_condition g N d (final_bound_matrix_quadratic_forms e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ factorial_bound_g_N_d g N d, height_bound_condition_elimination_height_bounds k (e k) (C k)) →
        diophantine_approximation_property_matrix_quadratic_forms g N d (combined_factorial_bound e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => final_bound_matrix_quadratic_forms e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => combined_factorial_bound e C x.1 x.2.1 x.2.2)

end matrix_quadratic_forms_2
