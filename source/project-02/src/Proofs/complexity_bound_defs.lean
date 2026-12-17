import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

open Encodable
variable {α : Type*} [Primcodable α]

def symmetric_integer_interval (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev pair_of_fin_functions (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariable_power_series_bounds

open Complex Module

variable {σ : Type} [Fintype σ]

def complexity_bound_B (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def iterated_complexity_bound (B : ℕ) : ℕ := (complexity_bound_B B + 1) ^ (B + 1)

def tower_bound_expression_multivariable_power_series_bounds (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * complexity_bound_B B + 2) ^ (2 * B * complexity_bound_B B) *
    (iterated_complexity_bound B + 1)) ^ 3 ^ iterated_complexity_bound B

def auxiliary_height_coefficient (B : ℕ) : ℕ := iterated_complexity_bound B + tower_bound_expression_multivariable_power_series_bounds B * B

end multivariable_power_series_bounds

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def four_times_four_pow_g (g : ℕ) : ℕ := 4 * 4 ^ g

def linear_times_four_times_four_pow_g_plus_one (g : ℕ) : ℕ := (g + 3) * four_times_four_pow_g g + 1

variable {g : ℕ}

def exponential_bound_parameter (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def aux_bound_g (g : ℕ) : ℕ := linear_times_four_times_four_pow_g_plus_one g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def factorial_power_bound_matrix_quadratic_forms_3 (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ linear_times_four_times_four_pow_g_plus_one g

def bound_expression_g_M_R (g M R : ℕ) : ℕ :=
  exponential_bound_parameter g M + aux_bound_g g + 2 ^ linear_times_four_times_four_pow_g_plus_one g * factorial_power_bound_matrix_quadratic_forms_3 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ}

def def_factorial_power_bound (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end matrix_quadratic_forms

end

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def pair_nat_to_int_cast (b : pair_of_fin_functions n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace schmidt_evertse_ferretti_toolkit

open Module Function Set

def borel_step (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (borel_step e)^[n + 1] n

end schmidt_evertse_ferretti_toolkit

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def factorial_bound_g (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex multivariable_power_series_bounds

def complex_bound_g_N (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * factorial_bound_g g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorial_bound_g g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end matrix_quadratic_forms

end

namespace multivariable_power_series_bounds

def exponential_bound_multivariable_power_series_bounds (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end multivariable_power_series_bounds

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Module

def tower_exponent_bound_matrix_quadratic_forms (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def auxiliary_bound_g_N (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N *
    ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N + tower_exponent_bound_matrix_quadratic_forms g N)) +
    tower_exponent_bound_matrix_quadratic_forms g N

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open schmidt_evertse_ferretti_toolkit Module Function Set

def base_count_bound (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def power_two_le_n (k g N : ℕ) : ℕ := (base_count_bound k g N + 1) * k + 2

def bound_k_g_N (k g N : ℕ) : ℕ :=
  base_count_bound k g N + power_two_le_n k g N * N ^ (2 * g) + power_two_le_n k g N + k + 1

def frame_degree (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (bound_k_g_N k g N) + power_two_le_n k g N * N ^ (2 * g) * k + k

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace multivariate_polynomial_homogeneous.discriminant_bound_number_field

open Module Real Finset

def discriminant_log_bound_coefficient (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end multivariate_polynomial_homogeneous.discriminant_bound_number_field

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open multivariable_power_series_bounds

def factorial_bound_product (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  def_factorial_power_bound g * (frame_degree e (auxiliary_bound_g_N g (def_factorial_power_bound g)) g (def_factorial_power_bound g)).factorial

def bound_composed_g (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  schmidt_evertse_ferretti_toolkit.bound e (bound_k_g_N (auxiliary_bound_g_N g (def_factorial_power_bound g)) g (def_factorial_power_bound g))

def composite_bound_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  bound_composed_g e g * (auxiliary_height_coefficient (bound_expression_g_M_R g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (bound_composed_g e g), C n d

def specialized_composite_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := composite_bound_matrix_quadratic_forms e C g (factorial_bound_product e g) d

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.discriminant_bound_number_field

open Matrix Module

def degree_bound_explicit (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end multivariate_polynomial_homogeneous.discriminant_bound_number_field

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open multivariable_power_series_bounds

def bound_expression_g_M (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end matrix_quadratic_forms

end
