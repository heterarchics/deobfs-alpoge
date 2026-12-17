import Proofs.factorial_power_auxiliary

namespace matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

open discriminant_bound_number_field lattice_embedding_norm_bounds bounded_star_subalgebra
open private composite_auxiliary_function_is_computable from Proofs.composite_function_computable

attribute [local irreducible] Computable

attribute [local fun_prop] discriminant_log_bound_coefficient_is_computable iterated_bound_fn_is_computable computable_auxiliary_function
  computable_factorial_bound_lattice_embedding_norm_bounds complexity_bound_computable_matrix_quadratic_forms bounding_constant_computability composite_auxiliary_function_is_computable

@[fun_prop] theorem finite_height_computability : Computable bound_sum_length :=
  galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd))

@[fun_prop] theorem dimension_bound_formula_computable : Computable dimension_bound_formula_bounded_star_subalgebra := by
  unfold dimension_bound_formula_bounded_star_subalgebra
  fun_prop

@[fun_prop] theorem bounding_function_n_computable : Computable bounding_function_n := by
  unfold bounding_function_n
  fun_prop

@[fun_prop] theorem computable_power_tower_base : Computable power_tower_base := by
  unfold power_tower_base
  fun_prop

@[fun_prop] theorem computable_aux_func_t_squared : Computable composite_factorial_power_auxiliary := by
  unfold composite_factorial_power_auxiliary
  fun_prop

@[fun_prop] theorem aux_func_factorial_chain_computable : Computable aux_t_factorial_chain := by
  unfold aux_t_factorial_chain
  fun_prop

@[fun_prop] theorem computable_aux_func_factorial_product : Computable aux_func_factorial_product := by
  unfold aux_func_factorial_product
  fun_prop

@[fun_prop] theorem computable_aux_func_power_chain : Computable aux_func_power_chain := by
  unfold aux_func_power_chain
  fun_prop

@[fun_prop] theorem computable_eval_with_offset : Computable eval_with_offset := by
  unfold eval_with_offset
  fun_prop

@[fun_prop] theorem computable_aux_func_three_pow : Computable aux_func_three_pow := by
  unfold aux_func_three_pow
  fun_prop

@[fun_prop] theorem computable_double_factorial_times_n : Computable double_factorial_times_n := by
  unfold double_factorial_times_n
  fun_prop

@[fun_prop] theorem tower_height_bound_computability : Computable tower_height_bound_matrix_quadratic_forms := by
  unfold tower_height_bound_matrix_quadratic_forms
  fun_prop

@[fun_prop] theorem aux_func_n_power_self_computability : Computable aux_func_n_power_self := by
  unfold aux_func_n_power_self
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_2 : Computable fun a => auxiliary_bound_expression_matrix_quadratic_forms (b a) (S a) := by
  unfold auxiliary_bound_expression_matrix_quadratic_forms
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_3 : Computable fun a => tower_exponent_bound_matrix_quadratic_forms (b a) (S a) := by
  unfold tower_exponent_bound_matrix_quadratic_forms
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_4 : Computable fun a => height_bound_formula_matrix_quadratic_forms_4 (b a) (S a) := by
  unfold height_bound_formula_matrix_quadratic_forms_4
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_5 : Computable fun a => bound_b_k (b a) (S a) := by
  unfold bound_b_k
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_6 : Computable fun a => aux_func_bS_composition (b a) (S a) := by
  unfold aux_func_bS_composition aux_func_shifted_arg
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_k_factorial_growth_bounds_and_computability_2 (hk : Computable k) : Computable fun a => aux_func_bSk_composite (b a) (S a) (k a) := by
  unfold aux_func_bSk_composite aux_func_power_plus_square
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_k_factorial_growth_bounds_and_computability_3 (hk : Computable k) : Computable fun a => height_bound_exponent_matrix_quadratic_forms (b a) (S a) (k a) := by
  simp only [height_bound_exponent_matrix_quadratic_forms, ← bound_sum_length.eq_1]
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_k_factorial_growth_bounds_and_computability_4 (hk : Computable k) :
    Computable fun a => aux_func_summation (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [aux_func_summation, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_lambda_b_n_S : Computable fun a => bounding_function_b_n_E (b a) (n a) (S a) := by
  simp only [bounding_function_b_n_E]
  fun_prop

@[fun_prop] theorem computable_lambda_b_n_k_S (hk : Computable k) :
    Computable fun a => tower_function_8 (b a) (n a) (k a) (S a) := by
  unfold tower_function_8
  fun_prop

@[fun_prop] theorem computable_filtered_coeff (hk : Computable k) :
    Computable fun a => aux_func_large_bound (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + eval_with_offset B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (discriminant_log_bound_coefficient x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => aux_func_bSk_composite (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [aux_func_large_bound] using u.comp (galois_stabilizer_arithmetic.prime_ideal_containment_set.add (galois_stabilizer_arithmetic.prime_ideal_containment_set.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_power_tower_base.comp (galois_stabilizer_arithmetic.prime_ideal_containment_set.add hb hk))))) w)

theorem computable_unfiltered_coeff : Computable fun a => aux_func_bnS_top_level (b a) (n a) (S a) := by
  unfold aux_func_bnS_top_level
  fun_prop

theorem computable_variant_coeff : Computable fun a => aux_func_bnS_expansion (b a) (n a) (S a) := by
  have k := galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (computable_lambda_b_S_factorial_growth_bounds_and_computability_6 hb hS)
  have l := computable_lambda_b_S_factorial_growth_bounds_and_computability_5 hb k
  have B := computable_filtered_coeff hb hS hn l
  have D := galois_stabilizer_arithmetic.prime_ideal_containment_set.add (galois_stabilizer_arithmetic.prime_ideal_containment_set.add (computable_lambda_b_n_k_S hb B hn k)
    (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul hn B) (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul (.const 2) (galois_stabilizer_arithmetic.prime_ideal_containment_set.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [aux_func_bnS_expansion] using
    galois_stabilizer_arithmetic.prime_ideal_containment_set.add (u.comp (galois_stabilizer_arithmetic.prime_ideal_containment_set.pow (.const 3) (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul D D))) (galois_stabilizer_arithmetic.prime_ideal_containment_set.add (galois_stabilizer_arithmetic.prime_ideal_containment_set.add k D) D)

theorem computable_factorial_growth_bounds_and_computability : Computable fun a => aux_func_final_composite (b a) (n a) (S a) := by
  unfold aux_func_final_composite
  fun_prop

end matrix_quadratic_forms_2.factorial_growth_bounds_and_computability
