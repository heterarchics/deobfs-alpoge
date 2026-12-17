import Proofs.theta_transformation_law_3
import Proofs.divisibility_height_bound_3
import Proofs.bounded_growth_ackermann
import Proofs.theta_series_quadratic_forms


noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

def ackermann_growth_bound_gaussian_theta_transformations_3 : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def ack_power_bound : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def growth_le_pow3_bound : Prop :=
  ∀ g : ℕ, gaussian_theta_lattice_bound.gaussian_sum_over_integer_lattice g ≤ 3 ^ g

def lower_bound_on_opaque_function_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ capped_threshold_value g

def param_upper_bound_exponential : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → theta_series_sum_height_discriminant_degree_bounds g c ≤ (1 + 4 / c ^ 2) ^ g

def param_poly_exp_upper_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    gaussian_lattice_sum_height_discriminant_degree_bounds g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def first_bound_implies_ackermann_le : Prop :=
  ackermann_growth_bound_gaussian_theta_transformations_3 → growth_le_pow3_bound → lower_bound_on_opaque_function_gaussian_theta_transformations →
    ∀ g : ℕ, ceiling_function_nat g ≤ shifted_ackermann 4 g

def second_bound_implies_ackermann_le : Prop :=
  ackermann_growth_bound_gaussian_theta_transformations_3 → lower_bound_on_opaque_function_gaussian_theta_transformations → param_upper_bound_exponential →
    ∀ g : ℕ, theta_bound_formula g (capped_threshold_value g) ≤ shifted_ackermann 4 g

def third_bound_implies_ackermann_le : Prop :=
  ackermann_growth_bound_gaussian_theta_transformations_3 → lower_bound_on_opaque_function_gaussian_theta_transformations → param_poly_exp_upper_bound →
    ∀ g : ℕ, frame_nat_bound_a g ≤ shifted_ackermann 4 g

def scaled_opaque_le_ackermann : Prop :=
  ∀ g : ℕ, 4 * matrix_quadratic_forms_2.def_factorial_power_bound g ≤ shifted_ackermann 4 g

def factorial_reciprocal_lower_bound : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (shifted_ackermann 4 (g + M) : ℝ)

def inductive_step_bound_gaussian_theta_transformations : Prop :=
  ackermann_growth_bound_gaussian_theta_transformations_3 → ack_power_bound →
    (∀ g, ceiling_function_nat g ≤ shifted_ackermann 4 g) →
    (∀ g, theta_bound_formula g (capped_threshold_value g) ≤ shifted_ackermann 4 g) →
    (∀ g, frame_nat_bound_a g ≤ shifted_ackermann 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (ge_pow_two h_proximity : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ shifted_ackermann r g) → (∀ g, ge_pow_two g ≤ shifted_ackermann r g) →
      (∀ g, h_proximity g ≤ shifted_ackermann r g) → ∀ g,
        explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12) ge_pow_two h_proximity g ≤
          shifted_ackermann (r + 15) g

def all_bounds_conjunction : Prop :=
  (∀ g, ceiling_function_nat g ≤ shifted_ackermann 4 g) ∧
    (∀ g, theta_bound_formula g (capped_threshold_value g) ≤ shifted_ackermann 4 g) ∧
    (∀ g, frame_nat_bound_a g ≤ shifted_ackermann 4 g) ∧ scaled_opaque_le_ackermann ∧
    factorial_reciprocal_lower_bound ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (ge_pow_two h_proximity : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ shifted_ackermann r g) → (∀ g, ge_pow_two g ≤ shifted_ackermann r g) →
      (∀ g, h_proximity g ≤ shifted_ackermann r g) → ∀ g,
        explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12) ge_pow_two h_proximity g ≤
          shifted_ackermann (r + 15) g

end bounded_height_framework_2.gaussian_theta_transformations

