module
public import Proofs.counting_bound_properties
public import Proofs.height_valuation_conjectures

@[expose] public section

namespace bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure

def height_coefficient_k (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def binomial_coefficient_Nk (N k : ℕ) : ℕ := N * (k + 2).choose 2

def scaled_binomial_Nk (N k : ℕ) : ℕ := 3 * (3 * k + 4) * binomial_coefficient_Nk N k

def extended_scaled_binomial (N k K : ℕ) : ℕ := 3 * binomial_coefficient_Nk N k * (height_coefficient_k k + K * (3 * k + 4))

def full_height_bound_expression (N k e K C : ℕ) : ℕ :=
  3 * binomial_coefficient_Nk N k * (height_coefficient_k k * e + 2 * (extended_scaled_binomial N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module bounded_height_framework_2.height_bound_conjectures

def main_height_bound_conjecture_height_bound_main_framework : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), good_tuple_condition_height_bound_conjectures_2 ρ →
    prod_x_minus_elements ρ x ≠ 0 → prod_x_minus_elements ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀) ≤ height_coefficient_k k * (log_height_of_inverses ρ x + finrank ℚ L)

def bounded_height_solution_bound : Prop :=
  ∀ N k e K C : ℕ, main_multivariable_approximation N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ → ∀ (x₀ : L) (x : Fin (extended_scaled_binomial N k K + 1) → L), prod_x_minus_elements ρ x₀ ≠ 0 →
      (∀ i, prod_x_minus_elements ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + sum_log_heights ρ + e)) →
      ∑ i, log_height_of_inverses ρ (x i) ≤ sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i)) +
          1 / ((scaled_binomial_Nk N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + sum_log_heights ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ full_height_bound_expression N k e K C

def main_implication_height_bound_main_framework : Prop := main_height_bound_conjecture_height_bound_main_framework → bounded_height_solution_bound

end

end bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure
