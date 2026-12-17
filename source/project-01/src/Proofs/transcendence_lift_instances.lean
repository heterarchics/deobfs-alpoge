import Proofs.transcendence_lift_instances_3

namespace matrix_quadratic_forms_2.ring_like_structure_on_relation

open discriminant_bound_number_field multivariable_power_series_bounds lattice_embedding_norm_bounds bounded_star_subalgebra

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j]
  [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] [bounded_by_iterate_transcendence_lift_instances H s w n] [relation_path_of_length H fun _ => e] [relation_path_of_length H E] [subadditive_bound_class H C]

instance : bounded_by_iterate_transcendence_lift_instances H s (bounding_constant_definition x) (i + 16) := .lift_single_arg x fun _ => by
  unfold bounding_constant_definition
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.eval_with_offset x) (i + 8) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.eval_with_offset
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_three_pow x) (i + 13) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_three_pow
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_power_chain x) (i + 6) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_power_chain
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_t_times_t2_pow_t x) (i + 6) := .lift_single_arg x fun _ => by
  unfold factorial_t_times_t2_pow_t
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (two_t_t2_pow_t x) (i + 7) := .lift_single_arg x fun _ => by
  unfold two_t_t2_pow_t
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (two_m_times_m_factorial x) (i + 9) := .lift_single_arg x fun _ => by
  unfold two_m_times_m_factorial
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (complexity_bound_function x) (i + 14) := .lift_single_arg x fun _ => by
  unfold complexity_bound_function
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_power_plus_square x) (i + 21) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_power_plus_square
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_bSk_composite x y z) (max i (max j k) + 42) := .lift₃ x y z fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_bSk_composite
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (height_bound_exponent_matrix_quadratic_forms x y z) (max i (max j k) + 10) := .lift₃ x y z fun _ => by
  unfold height_bound_exponent_matrix_quadratic_forms
  rw [map_length_sum_formula]
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_summation x y z) (max i (max j k) + 66) := .lift₃ x y z fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_summation
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_bound_expression x) (i + 17) := .lift_single_arg x fun _ => by
  unfold factorial_bound_expression
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_t_factorial_chain x) (i + 13) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_t_factorial_chain
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_factorial_product x) (i + 33) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_factorial_product
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_shifted_arg x) (i + 39) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_shifted_arg
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (composite_auxiliary_function x) (i + 17) := .lift_single_arg x fun _ => by
  unfold composite_auxiliary_function
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.composite_factorial_power_auxiliary x) (i + 21) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.composite_factorial_power_auxiliary
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_bS_composition x y) (max i j + 65) := .lift₂ x y fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_bS_composition
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.bound_sum_length x) (i + 9) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.bound_sum_length
  rw [map_length_sum_formula]
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (matrix_quadratic_forms_2.bound_sum_length x) (i + 9) := .lift_single_arg x fun _ => by
  unfold matrix_quadratic_forms_2.bound_sum_length
  rw [map_length_sum_formula]
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (double_factorial_times_n x) (i + 5) := .lift_single_arg x fun _ => by
  unfold double_factorial_times_n
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (tower_height_bound_matrix_quadratic_forms x) (i + 14) := .lift_single_arg x fun _ => by
  unfold tower_height_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_n_power_self x) (i + 25) := .lift_single_arg x fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_n_power_self
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_final_composite x y z) (max i (max j k) + 132) := .lift₃ x y z fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_final_composite
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (bounding_function_n x) (i + 8) := .lift_single_arg x fun _ => by
  unfold bounding_function_n
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_bound_expression_matrix_quadratic_forms x y) (max i j + 18) := .lift₂ x y fun _ => by
  unfold auxiliary_bound_expression_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (dimension_bound_formula_bounded_star_subalgebra x) (i + 9) := .lift_single_arg x fun _ => by
  unfold dimension_bound_formula_bounded_star_subalgebra
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.bounding_function_b_n_E x y z) (max i (max j k) + 49) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold factorial_growth_bounds_and_computability.bounding_function_b_n_E
  extract_lets Y'
  have : bounded_by_iterate_transcendence_lift_instances H t Y' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (scaled_enumeration_function e x) (i + 35) := .lift_single_arg x fun _ => by
  unfold scaled_enumeration_function
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (composed_bound_function_matrix_quadratic_forms e C x) (i + 93) := .lift_single_arg x fun t => by
  intro _
  unfold composed_bound_function_matrix_quadratic_forms auxiliary_bound_function_matrix_quadratic_forms
  extract_lets D'
  have : bounded_by_iterate_transcendence_lift_instances H t D' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (abelian_variety_classification.complexity_bound_composition e C x y) (max i j + 275) := .lift₂ x y fun _ => by
  unfold abelian_variety_classification.complexity_bound_composition
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (height_bound_formula_matrix_quadratic_forms_4 x y) (max i j + 4) := .lift₂ x y fun _ => by
  unfold height_bound_formula_matrix_quadratic_forms_4
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (tower_function_8 x y z u) (max i (max j (max k l)) + 21) := .lift_quadruple x y z u fun _ => by
  unfold tower_function_8
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_large_bound x y z u) (max i (max j (max k l)) + 53) := .lift_quadruple x y z u fun t => by
  intro _ _ _ _
  unfold factorial_growth_bounds_and_computability.aux_func_large_bound
  extract_lets D' B'
  have : bounded_by_iterate_transcendence_lift_instances H t D' _ := inferInstance
  have : bounded_by_iterate_transcendence_lift_instances H t B' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (bound_b_k x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold bound_b_k
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_bnS_top_level x y z) (max i (max j k) + 151) := .lift₃ x y z fun _ => by
  unfold factorial_growth_bounds_and_computability.aux_func_bnS_top_level
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_growth_bounds_and_computability.aux_func_bnS_expansion x y z) (max i (max j k) + 161) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold factorial_growth_bounds_and_computability.aux_func_bnS_expansion
  extract_lets k' B' D' H'
  have : bounded_by_iterate_transcendence_lift_instances H t k' _ := inferInstance
  have : bounded_by_iterate_transcendence_lift_instances H t B' _ := inferInstance
  have : bounded_by_iterate_transcendence_lift_instances H t D' _ := inferInstance
  have : bounded_by_iterate_transcendence_lift_instances H t H' _ := inferInstance
  exact .Le_antitone inferInstance (by decide)

end matrix_quadratic_forms_2.ring_like_structure_on_relation
