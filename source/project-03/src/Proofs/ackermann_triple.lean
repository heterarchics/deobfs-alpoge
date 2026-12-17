import Proofs.ackermann_growth_bounds
import Proofs.dual_basis_integrality
import Proofs.integral_over_adjoin_inverse
import Proofs.kaehler_differential_trace
import Proofs.transcendental_adjoin_integrality
import Proofs.heights_valuations_kahler_3
import Proofs.discriminant_log_height
import Proofs.ramsey_growth_lift_properties
import Proofs.integral_growth_transfer
import Proofs.growth_function_transfer
import Proofs.height_bound_roth_theorem

namespace bounded_height_framework.ackermann_triple_growth_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_3 valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.matrix_filtration_data

structure ackermann_triple_property (A B C : ℕ → ℕ) : Prop where
  integral_points_bound : Integral.integral_points_field_count_bound A
  degree : fiber_count_bound_heights_valuations_kahler B
  half_module : zero_set_cardinality_bound_heights_valuations_kahler B
  specific_integral_property_two : Integral.form_solutions_number_field_bound C
  line : collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (C 0)
  holds : collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (C 0)
  decomposition_3 : quadratic_field_height_bounds.collinear_or_cospherical_decomposition (C 0)

theorem ackermann_triple_from_growth_conditions {G A B C : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (frames : height_bound_multivariable G G) (hA : level_relation 1 (iterated_99_composition^[1] G) A)
    (hB : level_relation 5 (iterated_99_composition^[1] G) B) (hC : level_relation (0 + 1) (iterated_99_composition^[6] G) C) : ackermann_triple_property A B C := by
  have integral : Integral.lift_implies_all_bounds := Integral.integral_main_existence lift_implies_discriminant_height_bound_heights_valuations_kahler_2
    (integral_basis_to_valuation_existence integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds) (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds) kaehler_trace_equivalence_holds
  have up : ∀ i k n, k + i ≤ n → level_relation k (iterated_99_composition^[i] G) (iterated_99_composition^[n] G) := fun i k n hn => ⟨h.iterate_f_omega_is_fast_growing i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.iterate_f_omega_monotone (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → degree_constrained_height_bound (iterated_99_composition^[n] G) := fun n hn =>
    (growth_function_transfer (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (heights_valuations_kahler.main_theorem_32 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (heights_valuations_kahler.main_theorem_32 _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := quadratic_field_height_bounds.ramsey_graham_conjecture_statement_holds _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    quadratic_field_height_bounds.opaque_sum_property hC.lift f₆ c₆.1 c₆.2⟩

theorem fiber_count_table : ackermann_triple_property (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  ackermann_triple_from_growth_conditions unnamed_ackermann_triple_growth_bounds V.height_bound_roth_theorem.height_bound_specific_growth_height_bound_roth_theorem.1 (ackermann_bound_under_iteration unnamed_ackermann_triple_growth_bounds bounded_by_iterated_ack4 1 1 rfl)
    (ackermann_bound_under_iteration unnamed_ackermann_triple_growth_bounds bounded_by_iterated_ack4 5 1 rfl) (ackermann_bound_under_iteration unnamed_ackermann_triple_growth_bounds bounded_by_iterated_ack4 (0 + 1) 6 rfl)

theorem ack11_shift_degree : fiber_count_bound_heights_valuations_kahler fun g => ack 11 (g + 5) := fiber_count_table.degree

theorem ack11_shift : zero_set_cardinality_bound_heights_valuations_kahler fun g => ack 11 (g + 5) := fiber_count_table.half_module

theorem ack7_shift_integral : Integral.integral_points_field_count_bound fun g => ack 7 (g + 5) := fiber_count_table.integral_points_bound

theorem ack12_shift_integral : Integral.form_solutions_number_field_bound fun g => ack 12 (g + 5) := fiber_count_table.specific_integral_property_two

theorem ack12_5_line_property : collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (ack 12 5) := by
  have h := fiber_count_table.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem ack12_5_property_ackermann_triple_growth_bounds_2 : collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (ack 12 5) := by
  have h := fiber_count_table.holds
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem ack12_5_property_ackermann_triple_growth_bounds_3 : quadratic_field_height_bounds.collinear_or_cospherical_decomposition (ack 12 5) := by
  have h := fiber_count_table.decomposition_3
  beta_reduce at h
  rwa [Nat.zero_add] at h

end bounded_height_framework.ackermann_triple_growth_bounds
