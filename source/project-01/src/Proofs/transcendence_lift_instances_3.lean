import Proofs.iterate_growth_bounds

namespace matrix_quadratic_forms_2.ring_like_structure_on_relation

open discriminant_bound_number_field multivariable_power_series_bounds lattice_embedding_norm_bounds bounded_star_subalgebra

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j]
  [bounded_by_iterate_transcendence_lift_instances H s z k] [bounded_by_iterate_transcendence_lift_instances H s u l] [bounded_by_iterate_transcendence_lift_instances H s v m] [bounded_by_iterate_transcendence_lift_instances H s w n] [relation_path_of_length H fun _ => e] [relation_path_of_length H E] [subadditive_bound_class H C]

instance : bounded_by_iterate_transcendence_lift_instances H s (power_tower_base x) (i + 8) := .lift_single_arg x fun _ => by
  unfold power_tower_base
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (discriminant_log_bound_coefficient x) (i + 7) := .lift_single_arg x fun _ => by
  unfold discriminant_log_bound_coefficient
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (iterated_bound_fn x) (i + 16) := .lift_single_arg x fun _ => by
  unfold iterated_bound_fn
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (base_count_bound x y z) (max i (max j k) + 5) := .lift₃ x y z fun _ => by
  unfold base_count_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (power_two_le_n x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold power_two_le_n
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (size x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold size
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (tower_exponent_bound_matrix_quadratic_forms x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold tower_exponent_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (tower_degree_bound_matrix_quadratic_forms x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold tower_degree_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (def_factorial_power_bound x) (i + 5) := .lift_single_arg x fun _ => by
  unfold def_factorial_power_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (size_based_bound e x) (i + 30) := .lift_single_arg x fun _ => by
  unfold size_based_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (complexity_bound_B x) (i + 9) := .lift_single_arg x fun _ => by
  unfold complexity_bound_B
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (iterated_complexity_bound x) (i + 11) := .lift_single_arg x fun _ => by
  unfold iterated_complexity_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (witt_poly_degree_bound_witt_vector_height_bounds_3_3 x) (i + 15) := .lift_single_arg x fun _ => by
  unfold witt_poly_degree_bound_witt_vector_height_bounds_3_3
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_height_coefficient x) (i + 17) := .lift_single_arg x fun _ => by
  unfold auxiliary_height_coefficient
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (exponential_bound_parameter x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold exponential_bound_parameter
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (four_times_four_pow_g x) (i + 4) := .lift_single_arg x fun _ => by
  unfold four_times_four_pow_g
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (linear_times_four_times_four_pow_g_plus_one x) (i + 6) := .lift_single_arg x fun _ => by
  unfold linear_times_four_times_four_pow_g_plus_one
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (aux_bound_g x) (i + 7) := .lift_single_arg x fun _ => by
  unfold aux_bound_g
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (aux_power_bound_g_M_R x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold aux_power_bound_g_M_R
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_total_count x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold auxiliary_total_count
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (composite_bound_matrix_quadratic_forms e C x y z) (max i (max j k) + 39) := .lift₃ x y z fun _ => by
  unfold composite_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (intermediate_bound e x y z) (max i (max j k) + 16) := .lift₃ x y z fun _ => by
  unfold intermediate_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_bound_product e x) (i + 34) := .lift_single_arg x fun _ => by
  unfold factorial_bound_product
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (specialized_composite_bound e C x y) (max i j + 73) := .lift₂ x y fun _ => by
  unfold specialized_composite_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (growth_bound_index e C x y) (max i j + 93) := .lift₂ x y fun _ => by
  unfold growth_bound_index
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (combined_growth_bound_matrix_quadratic_forms e C (x, y, z)) (max i (max j k) + 133) := .lift₃ x y z fun _ => by
  unfold combined_growth_bound_matrix_quadratic_forms
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_factorial_power x) (i + 6) := .lift_single_arg x fun _ => by
  unfold auxiliary_factorial_power
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_nat_function_t_def x) (i + 10) := .lift_single_arg x fun _ => by
  unfold auxiliary_nat_function_t_def
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (factorial_bound_gkn x y z) (max i (max j k) + 9) := .lift₃ x y z fun _ => by
  unfold factorial_bound_gkn
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (effective_bound_composition e x y) (max i j + 10) := .lift₂ x y fun _ => by
  unfold effective_bound_composition
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (polynomial_n_r_bound x) (i + 9) := .lift_single_arg x fun _ => by
  unfold polynomial_n_r_bound
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (secondary_bound_formula e x y z) (max i (max j k) + 23) := .lift₃ x y z fun _ => by
  unfold secondary_bound_formula
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (effective_bound_formula x y z u) (max i (max j (max k l)) + 13) := .lift_quadruple x y z u fun _ => by
  unfold effective_bound_formula
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_double_sum_factorial_def e x) (i + 58) := .lift_single_arg x fun _ => by
  unfold auxiliary_double_sum_factorial_def
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (degree_bound_formula_matrix_quadratic_forms_2 x) (i + 6) := .lift_single_arg x fun _ => by
  unfold degree_bound_formula_matrix_quadratic_forms_2
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (tertiary_bound_formula x y z u v) (max i (max j (max k (max l m))) + 16) := .lift_quintuple x y z u v fun _ => by
  unfold tertiary_bound_formula
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (exponential_bound_multivariable_power_series_bounds x y z u) (max i (max j (max k l)) + 6) := .lift_quadruple x y z u fun _ => by
  unfold exponential_bound_multivariable_power_series_bounds
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (explicit_nonzero_constant x) (i + 11) := .lift_single_arg x fun _ => by
  unfold explicit_nonzero_constant
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (complexity_bound_gN x y) (max i j + 20) := .lift₂ x y fun _ => by
  unfold complexity_bound_gN
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_nat_function_g_N_def x y) (max i j + 43) := .lift₂ x y fun _ => by
  unfold auxiliary_nat_function_g_N_def
  exact .Le_antitone inferInstance (by decide)

instance : bounded_by_iterate_transcendence_lift_instances H s (auxiliary_double_sum_power_def e C x) (i + 78) := .lift_single_arg x fun t => by
  unfold auxiliary_double_sum_power_def
  exact .Le_antitone (.G_sum (b := fun _ => .G_sum (b := fun _ => by
    extract_lets N d n
    have : bounded_by_iterate_transcendence_lift_instances H t d _ := inferInstance
    have : bounded_by_iterate_transcendence_lift_instances H t n _ := inferInstance
    infer_instance))) (by decide)

end matrix_quadratic_forms_2.ring_like_structure_on_relation
