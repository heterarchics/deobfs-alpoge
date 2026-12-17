import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Proofs.complexity_bound_defs

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def iterate_prefix_expansion (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (integer_primitive_recursive.symmetric_integer_interval b).map (· :: l))^[k] [[]]

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def degree_bound_formula_matrix_quadratic_forms_2 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def factorial_bound_gkn (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def effective_bound_composition (e : ℕ → ℕ) (n r : ℕ) : ℕ := schmidt_evertse_ferretti_toolkit.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def polynomial_n_r_bound (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Module

def degree_bound_formula_matrix_quadratic_forms_4 (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + tower_exponent_bound_matrix_quadratic_forms g (2 * k * (d * N ^ 2)) + g

def scaled_degree_expression (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (effective_bound_composition e n (polynomial_n_r_bound n * d + 1) + n * n) * (d * N ^ 2)

def composite_degree_bound_matrix_quadratic_forms (g d n c s : ℕ) : ℕ :=
  d * ((polynomial_n_r_bound n * d + 1) * (c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d)) +
  polynomial_n_r_bound n * ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d + 1) + s) +
    ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d)

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Finset multivariable_power_series_bounds

def auxiliary_nat_function_g_N_def (g N : ℕ) : ℕ := auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (complex_bound_g_N g N) 8 (4 * (g + 1)) (4 ^ g))

def auxiliary_nat_function_t_def (t : ℕ) : ℕ := tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2

def auxiliary_factorial_power (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def auxiliary_double_sum_factorial_def (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * def_factorial_power_bound g
  let d := factorial_bound_gkn g k N
  scaled_degree_expression e N d (degree_bound_formula_matrix_quadratic_forms_4 g k N d)).factorial

def double_sum_exponential_bound (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * def_factorial_power_bound g
  let d := factorial_bound_gkn g k N
  let n := degree_bound_formula_matrix_quadratic_forms_4 g k N d
  (2 * 3 ^ composite_degree_bound_matrix_quadratic_forms g d n (auxiliary_nat_function_g_N_def g N) (∑ m ∈ range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def blowup_square_main_step (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (auxiliary_nat_function_t_def (G + x.1 + auxiliary_double_sum_factorial_def e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (double_sum_exponential_bound e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def iterated_pair_second_component (g d : ℕ) : ℕ :=
  let G := 8 * g * auxiliary_factorial_power (g + d)
  ((blowup_square_main_step e C G)^[G + 1] (1, 1)).2

end matrix_quadratic_forms

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def bounding_constant_definition (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * auxiliary_bound_g_N g 2).factorial

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open multivariable_power_series_bounds

def scaled_enumeration_function (e : ℕ → ℕ) (g : ℕ) : ℕ := factorial_bound_product e g * bounding_constant_definition g

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix Module NumberField

def factorial_power_bound_matrix_quadratic_forms_2 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous
namespace matrix_quadratic_forms

open NumberField IntermediateField Finset

def cumulative_complexity_bound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := discriminant_bound_number_field.degree_bound_explicit (factorial_power_bound_matrix_quadratic_forms_2 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def composed_bound_function_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  cumulative_complexity_bound (scaled_enumeration_function e) fun g => composite_bound_matrix_quadratic_forms e C g (scaled_enumeration_function e g)

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module Real

def aux_n_double_function (n : ℕ) : ℕ :=
  discriminant_bound_number_field.degree_bound_explicit n + discriminant_bound_number_field.discriminant_log_bound_coefficient (discriminant_bound_number_field.degree_bound_explicit n)

end matrix_quadratic_forms

end

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace Module Matrix

def factorial_t_times_t2_pow_t (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def two_t_t2_pow_t (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def two_m_times_m_factorial (t : ℕ) : ℕ := 2 * two_t_t2_pow_t t * (two_t_t2_pow_t t).factorial

def aux_t_expression (t : ℕ) : ℕ :=
  t.factorial * (two_m_times_m_factorial t * (t * (factorial_t_times_t2_pow_t t * (two_m_times_m_factorial t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end lattice_embedding_norm_bounds

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def aux_t_expression_b_lattice_embedding_norm_bounds (t : ℕ) : ℕ := t.factorial *
  (two_m_times_m_factorial t * (t * (factorial_t_times_t2_pow_t t * t * (two_m_times_m_factorial t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end lattice_embedding_norm_bounds

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def aux_ghm_exponent (g M H : ℕ) : ℕ :=
  ((iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def aux_t_squared_expression (t : ℕ) : ℕ :=
  t * t * (factorial_t_times_t2_pow_t (t * t) * t.factorial * two_m_times_m_factorial (t * t)) ^ 2 + t

end matrix_quadratic_forms

section
open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module
open scoped IntermediateField

def double_factorial_times_n (n : ℕ) : ℕ := (2 ^ n).factorial * n

def tower_height_bound_matrix_quadratic_forms (n : ℕ) : ℕ := double_factorial_times_n n + (n.factorial ^ ((double_factorial_times_n n ^ double_factorial_times_n n + 1) *
  (2 * (double_factorial_times_n n ^ double_factorial_times_n n) ^ 2)) * 2 ^ double_factorial_times_n n + 2) ^ double_factorial_times_n n

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def height_bound_formula_matrix_quadratic_forms_4 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous
namespace matrix_quadratic_forms

open Module

def bound_b_k (b k : ℕ) : ℕ := 16 * k * tower_exponent_bound_matrix_quadratic_forms b (16 * k) * k

def tower_function_8 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ tower_exponent_bound_matrix_quadratic_forms b (16 * k)) ^ 2 *
    (height_bound_formula_matrix_quadratic_forms_4 B (tower_exponent_bound_matrix_quadratic_forms b (16 * k) * height_bound_formula_matrix_quadratic_forms_4 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + tower_exponent_bound_matrix_quadratic_forms b (16 * k) + height_bound_formula_matrix_quadratic_forms_4 B B * n + n

end matrix_quadratic_forms

end

namespace bounded_star_subalgebra

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def dimension_bound_formula_bounded_star_subalgebra (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end bounded_star_subalgebra

section
open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

section
open Matrix Module NumberField

def aux_bn_exponential_bound (b n : ℕ) : ℕ :=
  factorial_power_bound_matrix_quadratic_forms_2 b + n + 3 ^ (discriminant_bound_number_field.discriminant_log_bound_coefficient (factorial_power_bound_matrix_quadratic_forms_2 b) * (n * n.factorial + n + 1))

end

end matrix_quadratic_forms

end

section
open multivariate_polynomial_homogeneous
namespace matrix_quadratic_forms.all_bounds_with_ackermann_constants

open NumberField lattice_embedding_norm_bounds bounded_star_subalgebra

def aux_h_list_length_sum (H : ℕ) : ℕ :=
  ((iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def aux_bne_expression (b n E : ℕ) : ℕ :=
  let Y := discriminant_bound_number_field.discriminant_log_bound_coefficient E * (aux_bn_exponential_bound b n * (aux_bn_exponential_bound b n).factorial + aux_bn_exponential_bound b n +
    1)
  dimension_bound_formula_bounded_star_subalgebra ((aux_h_list_length_sum (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def composite_factorial_power_auxiliary (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (aux_t_expression (t * t)).factorial * (aux_t_expression (t * t)).factorial

def aux_t_factorial_cubed (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * two_m_times_m_factorial (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def aux_func_factorial_product (t : ℕ) : ℕ := (aux_t_expression_b_lattice_embedding_norm_bounds (aux_t_factorial_cubed t)).factorial * t.factorial * t.factorial

def aux_func_shifted_arg (t : ℕ) : ℕ := aux_func_factorial_product (t + (16 ^ t) ^ t * 16)

def aux_func_bS_composition (b S : ℕ) : ℕ := aux_func_shifted_arg (composite_factorial_power_auxiliary (S + 16 * b) + 2 * b)

def aux_func_power_chain (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def aux_func_power_plus_square (t : ℕ) : ℕ := aux_func_power_chain (aux_t_squared_expression t) + t * t

def eval_with_offset (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def aux_power_of_three (n : ℕ) : ℕ := 3 ^ (eval_with_offset (n + 8) + n)

def aux_bsk_exponent (b S k : ℕ) : ℕ :=
  aux_power_of_three (aux_n_double_function (b + 8 + k.factorial) + S +
    (9 * b + (aux_func_power_plus_square (S + 16 * b + k)).factorial))

def aux_bnst_bound (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (discriminant_bound_number_field.discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) + (discriminant_bound_number_field.degree_bound_explicit
    (b + t) +
    3 ^ (discriminant_bound_number_field.discriminant_log_bound_coefficient (discriminant_bound_number_field.degree_bound_explicit (b + t)) * (n * n.factorial + n + 1))) +
      (aux_bsk_exponent b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + eval_with_offset B

def aux_func_bnS_expansion (b n S : ℕ) : ℕ :=
  let k := (aux_func_bS_composition b S).factorial
  let B := aux_bnst_bound b n S (bound_b_k b k)
  let D := tower_function_8 b n k B + n * B * (2 * bound_b_k b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def aux_bsk_sum (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := aux_n_double_function (b + 8 * bounding_constant_definition g + k.factorial) + aux_bsk_exponent b S k +
    (g + g + 1 + 8 * bounding_constant_definition g)
  aux_ghm_exponent g (8 * bounding_constant_definition g) (3 ^ (eval_with_offset Y + Y)) * 2 ^ k.factorial ^ (g + g)

def aux_func_n_power_self (n : ℕ) : ℕ := aux_h_list_length_sum (tower_height_bound_matrix_quadratic_forms n) * n ^ aux_h_list_length_sum (tower_height_bound_matrix_quadratic_forms n)

def aux_func_final_composite (b n S : ℕ) : ℕ :=
  aux_bsk_sum b S (aux_func_bS_composition b S) * aux_func_n_power_self (3 ^ (2 * b * (2 * b)) + n + 3)

end matrix_quadratic_forms.all_bounds_with_ackermann_constants

end

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def aux_ecgn_expression (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  aux_n_double_function n + aux_n_double_function n * ((List.range (aux_n_double_function n + 1)).map
    (specialized_composite_bound e C g)).sum

def combined_growth_bound_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  aux_ecgn_expression e C (8 * x.1) (x.1 + factorial_bound_product e (8 * x.1) + x.2.1) +
    aux_ecgn_expression e C x.1 (x.1 + factorial_bound_product e x.1 + x.2.1 + x.2.2)

end matrix_quadratic_forms

end

namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def t_bound_exponent (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def rho_t_bound (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end quadratic_form_bounds

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace quadratic_form_bounds

open Matrix

def height_bound_sq_times_dim (t : ℕ) : ℕ := t * t * (t + t_bound_exponent t)

def aux_t_expression_a (t : ℕ) : ℕ :=
  rho_t_bound t ((1 + t ^ 2 + (2 + rho_t_bound t (2 * t * (t + t_bound_exponent t)))) *
    height_bound_sq_times_dim t)

def exponent_bound_quadratic_form_bounds_2 (t : ℕ) : ℕ := (t * aux_t_expression_a t + 1) ^ (2 * aux_t_expression_a t + 1) ^ (t * (t * t))

def aux_t_expression_b_quadratic_form_bounds_2 (t : ℕ) : ℕ :=
  rho_t_bound t (height_bound_sq_times_dim t + t * t * (exponent_bound_quadratic_form_bounds_2 t * exponent_bound_quadratic_form_bounds_2 t * height_bound_sq_times_dim t))

end quadratic_form_bounds

end

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace Module

def lattice_isomorphism_bound (t : ℕ) : ℕ := quadratic_form_bounds.aux_t_expression_b_quadratic_form_bounds_2 (t + (t * two_m_times_m_factorial t) ^ 2)

end lattice_embedding_norm_bounds

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds RealInnerProductSpace

def quartic_factorial_expression (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * two_m_times_m_factorial (t * t))

def scaled_bound_function_definition (t : ℕ) : ℕ := lattice_isomorphism_bound (quartic_factorial_expression t) * t

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix

def bounding_function_t_matrix_quadratic_forms_2 (t : ℕ) : ℕ := scaled_bound_function_definition (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end matrix_quadratic_forms

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix


def factorial_power_expression (t : ℕ) : ℕ :=
  bounding_function_t_matrix_quadratic_forms_2 t + t.factorial * (t.factorial * bounding_function_t_matrix_quadratic_forms_2 t + 1) ^ t

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

variable {β D S : ℕ → ℕ}

namespace all_bounds_with_ackermann_constants

def diophantine_formula_with_offset (b S k : ℕ) : ℕ := factorial_power_expression (composite_factorial_power_auxiliary (S + 16 * b) + k + 2 * b)

end all_bounds_with_ackermann_constants

end matrix_quadratic_forms
