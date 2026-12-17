import Proofs.exponential_bound_estimates
import Proofs.bounded_computability_hierarchy

namespace bounded_height_framework_2.gaussian_theta_transformations

open matrix_quadratic_forms_2

private theorem bounded_computable_fn_identity : bounded_computable_fn id 0 fun g : ℕ => g :=
  .lift_to_extended_index .id fun _ => le_rfl

private theorem digit_sum_offset_by_c {c : ℕ} (hc : c ≤ 99) : bounded_computable_fn id 1 fun g : ℕ => g + c :=
  bounded_computable_fn_identity.add (.const hc)

private theorem digit_sum_power_by_c {c : ℕ} (hc : c ≤ 99) : bounded_computable_fn id 1 fun g : ℕ => c ^ g :=
  (bounded_computable_fn.const hc).pow bounded_computable_fn_identity

private theorem id_3 : bounded_computable_fn id 3 def_factorial_power_bound :=
  show bounded_computable_fn id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((bounded_computable_fn.const (c := 2) (by decide)).pow (digit_sum_offset_by_c (by decide))).mul
      (digit_sum_offset_by_c (by decide)).computable_factorial_computable_function_closure_5

private theorem id_4 : bounded_computable_fn id 4 fun g => tower_exponent_bound_matrix_quadratic_forms g 2 :=
  show bounded_computable_fn id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((digit_sum_offset_by_c (by decide)).mono (by decide)).mul
      (((digit_sum_offset_by_c (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (bounded_computable_fn_identity.mono (by decide)))

private theorem id_9 : bounded_computable_fn id 9 fun g => tower_degree_bound_matrix_quadratic_forms g 2 := by
  have e := id_4
  have p : bounded_computable_fn id 5 fun g => (g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g 2 :=
    ((digit_sum_offset_by_c (by decide)).mono (by decide)).pow e
  have q : bounded_computable_fn id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (digit_sum_power_by_c (by decide)).mul (digit_sum_power_by_c (by decide))
  change bounded_computable_fn id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g 2 *
    ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g 2 + tower_exponent_bound_matrix_quadratic_forms g 2)) + tower_exponent_bound_matrix_quadratic_forms g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem id_12 : bounded_computable_fn id 12 bounding_constant_definition :=
  show bounded_computable_fn id 12 fun g => 2 * ((4 ^ g + 1) * tower_degree_bound_matrix_quadratic_forms g 2).factorial from
    (bounded_computable_fn.const (by decide)).mul
      (((((digit_sum_power_by_c (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        id_9).computable_factorial_computable_function_closure_5)

private theorem id_13 : bounded_computable_fn id 13 conductivity_threshold :=
  show bounded_computable_fn id 13 fun g => def_factorial_power_bound g * bounding_constant_definition g from
    (id_3.mono (by decide)).mul id_12

theorem main_result_113 : linear_bound_by_exponential_10 := fun g =>
  (id_13.ack5_bound_at_level_250 (by decide) g).trans (ack_mono_left _ (by decide))

end bounded_height_framework_2.gaussian_theta_transformations
