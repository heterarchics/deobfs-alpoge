import Proofs.quadratic_form_auxiliary_data
import Proofs.computable_growth_regularity
import Proofs.computable_quadratic_forms

namespace matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

open galois_stabilizer_spec NumberField discriminant_bound_number_field lattice_embedding_norm_bounds bounded_star_subalgebra Height

def bound_sum_length (H : ℕ) : ℕ := ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def bounding_function_b_n_E (b n E : ℕ) : ℕ :=
  let Y := discriminant_log_bound_coefficient E * (auxiliary_bound_expression_matrix_quadratic_forms b n * (auxiliary_bound_expression_matrix_quadratic_forms b n).factorial + auxiliary_bound_expression_matrix_quadratic_forms b n + 1)
  dimension_bound_formula_bounded_star_subalgebra ((bound_sum_length (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def composite_factorial_power_auxiliary (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (composite_auxiliary_function (t * t)).factorial * (composite_auxiliary_function (t * t)).factorial

def aux_t_factorial_chain (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * two_m_times_m_factorial (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def aux_func_factorial_product (t : ℕ) : ℕ := (factorial_bound_expression (aux_t_factorial_chain t)).factorial * t.factorial * t.factorial

def aux_func_shifted_arg (t : ℕ) : ℕ := aux_func_factorial_product (t + (16 ^ t) ^ t * 16)

def aux_func_bS_composition (b S : ℕ) : ℕ := aux_func_shifted_arg (composite_factorial_power_auxiliary (S + 16 * b) + 2 * b)

def aux_func_power_chain (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def aux_func_power_plus_square (t : ℕ) : ℕ := aux_func_power_chain (complexity_bound_function t) + t * t

def eval_with_offset (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def aux_func_three_pow (n : ℕ) : ℕ := 3 ^ (eval_with_offset (n + 8) + n)

def aux_func_bSk_composite (b S k : ℕ) : ℕ :=
  aux_func_three_pow (iterated_bound_fn (b + 8 + k.factorial) + S + (9 * b + (aux_func_power_plus_square (S + 16 * b + k)).factorial))

def aux_func_large_bound (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) + (power_tower_base (b + t) +
    3 ^ (discriminant_log_bound_coefficient (power_tower_base (b + t)) * (n * n.factorial + n + 1))) + (aux_func_bSk_composite b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + eval_with_offset B

def aux_func_bnS_top_level (b n S : ℕ) : ℕ := tower_function_8 b n (aux_func_bS_composition b S).factorial
  (aux_func_large_bound b n S (bound_b_k b (aux_func_bS_composition b S).factorial))

def aux_func_bnS_expansion (b n S : ℕ) : ℕ :=
  let k := (aux_func_bS_composition b S).factorial
  let B := aux_func_large_bound b n S (bound_b_k b k)
  let D := tower_function_8 b n k B + n * B * (2 * bound_b_k b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def aux_func_summation (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := iterated_bound_fn (b + 8 * bounding_constant_definition g + k.factorial) + aux_func_bSk_composite b S k + (g + g + 1 + 8 * bounding_constant_definition g)
  height_bound_exponent_matrix_quadratic_forms g (8 * bounding_constant_definition g) (3 ^ (eval_with_offset Y + Y)) * 2 ^ k.factorial ^ (g + g)

def aux_func_n_power_self (n : ℕ) : ℕ := bound_sum_length (tower_height_bound_matrix_quadratic_forms n) * n ^ bound_sum_length (tower_height_bound_matrix_quadratic_forms n)

def aux_func_final_composite (b n S : ℕ) : ℕ :=
  aux_func_summation b S (aux_func_bS_composition b S) * aux_func_n_power_self (3 ^ (2 * b * (2 * b)) + n + 3)

structure bounded_height_number_field_conditions (b n S : ℕ) : Prop where
  character_polynomial_existence : bounded_finrank_property_transfer b n fun F => ∀ χ, cyclotomic_character_action χ →
    ∃ P, polarization_condition_matrix_quadratic_forms_2 F.complex P (aux_func_bS_composition b S).factorial ∧ ∀ s, modular_polarization_relation (F.law s) (χ s) P P
  equations : ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    bounded_rank_property b n A → parametrized_solution_set_condition (aux_func_bnS_top_level b n S) (logHeight₁ · ≤ aux_func_bnS_top_level b n S) A
  computable_structure_def : ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → bounded_rank_property b n A →
      ∃ m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) (aux_func_bS_composition b S).factorial m,
        c.good_hypotheses K n ∧ c.choice_admissibility (aux_func_bnS_expansion b n S) ∧ c.chamber_condition A
  classes : ∀ g ≤ b, exists_conjugate_pair g (min b n) n (aux_func_final_composite b n S)

def implies_bounded_height_conditions : Prop :=
  ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → ∀ b n E, composed_bound_function_matrix_quadratic_forms e C b ≤ E → bounded_height_number_field_conditions b n (bounding_function_b_n_E b n E)

end matrix_quadratic_forms_2.factorial_growth_bounds_and_computability
