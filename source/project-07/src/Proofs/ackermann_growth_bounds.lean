import Proofs.shifted_growth_pairwise
import Proofs.opaque_function_property
import Proofs.integral_growth_transfer
import Proofs.bounded_elliptic_curve_points
import Proofs.discriminant_log_height
import Proofs.integral_over_adjoin_inverse
import Proofs.transcendental_adjoin_integrality
import Proofs.kaehler_differential_trace
import Proofs.dual_basis_integrality
import Proofs.adjoin_transcendental

namespace bounded_height_framework.ackermann_growth_computability
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_4 valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.matrix_filtration_data

def ackermann_based_growth (g : ℕ) : ℕ := ack 14 (g + 5)

def composed_iterate_bound : ℕ → ℕ := iterated_99_composition^[11] fun b => ack (4 * b + 21) (b + 5)

theorem ackermann_based_is_computable : Computable ackermann_based_growth :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem iterated_growth_decomposition : composed_iterate_bound = iterated_99_composition (iterated_99_composition degree_n_shifted_growth) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [composed_iterate_bound, degree_n_shifted_growth, h]

theorem iterated_growth_is_computable : Computable composed_iterate_bound := by
  rw [iterated_growth_decomposition]
  exact computability_preservation_result _ (computability_preservation_result _ (computability_of_iterated_ack computability_preservation_result))

private theorem iterate_composition_lemma {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem iterated_ack_bound_composition (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    iterated_99_composition^[1] (iterated_99_composition (iterated_99_composition^[7] G)) b ≤ (ack 13)^[5] b := by
  have h_sub_ne_zero := iterate_iterate_ack_bound hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at h_sub_ne_zero
  rw [iterate_composition_lemma]
  exact h_sub_ne_zero

private theorem defined_function_equals_seven_fold_iterate : defined_natural_function_via_opaque_constructor = iterated_99_composition (iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) := rfl

private theorem ack13_bound (b : ℕ) : iterated_99_composition^[1] defined_natural_function_via_opaque_constructor b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => iterated_99_composition^[1] F b) defined_function_equals_seven_fold_iterate)).trans
    (iterated_ack_bound_composition (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) tower_bound_bounded_by_iterated_ack4 b)

theorem one_ackermann_growth_computability : level_relation 1 defined_natural_function_via_opaque_constructor ackermann_based_growth := by
  have hG : good_function_structure_probabilistic_independence_bounds defined_natural_function_via_opaque_constructor := by
    rw [defined_natural_function_via_opaque_constructor]
    exact poly_house_condition_for_nat_function.iterated_99_composition
  refine ⟨hG, fun b => ?_⟩
  have hA := iterate_ack_bound_algebraic_independence_bounding 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [ackermann_based_growth]
  exact (ack13_bound b).trans hA

theorem unnamed_ackermann_growth_computability_2 : good_function_structure_probabilistic_independence_bounds degree_n_shifted_growth := by
  have h : good_function_structure_probabilistic_independence_bounds fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((poly_house_condition_for_nat_function.2 b).trans (iterated_tower_bound_by_ack12 b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [degree_n_shifted_growth]
  exact h.iterate_f_omega_is_fast_growing 9

theorem implies_iterate {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : level_relation 1 G (iterated_99_composition G) := ⟨h, fun _ => le_rfl⟩

theorem unnamed_ackermann_growth_computability_3 : degree_constrained_height_bound (iterated_99_composition degree_n_shifted_growth) :=
  (growth_function_transfer (implies_iterate unnamed_ackermann_growth_computability_2)).2 pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth.1

theorem main_theorem_17 : Integral.lift_implies_all_bounds :=
  Integral.integral_main_existence lift_implies_discriminant_height_bound_heights_valuations_kahler_2 (integral_basis_to_valuation_existence integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds) (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)
    kaehler_trace_equivalence_holds

theorem integral_zero_ackermann_growth_computability : Integral.integral_points_count_bound (ackermann_based_growth 0) := ((main_theorem_17 _ _ one_ackermann_growth_computability).1 function_satisfies).1

theorem zero_ackermann_growth_computability : elliptic_curve_height_bounds.bounded_elliptic_curve_integer_points (ackermann_based_growth 0) :=
  elliptic_curve_height_bounds.integral_bound_implies_bounded_points integral_zero_ackermann_growth_computability

theorem integral_ackermann_growth_computability_3 : Integral.scaling_height_bound_integral_point_heights_2 ackermann_based_growth :=
  ((main_theorem_17 _ _ one_ackermann_growth_computability).1 function_satisfies).2.1

theorem integral_ackermann_growth_computability_4 : Integral.binary_form_representations_bound ackermann_based_growth := ((main_theorem_17 _ _ one_ackermann_growth_computability).1 function_satisfies).2.2

theorem integral_ackermann_growth_computability_5 : Integral.integral_points_bound_def ackermann_based_growth :=
  Integral.integral_growth_conclusion lift_implies_discriminant_height_bound_heights_valuations_kahler_2 _ _ one_ackermann_growth_computability.1
    (fun b => (one_ackermann_growth_computability.1.pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans
      (by have h := one_ackermann_growth_computability.2 b; rwa [Function.iterate_one] at h)) function_satisfies

theorem integral_ackermann_growth_computability_6 : Integral.integral_points_field_count_bound composed_iterate_bound := by
  rw [iterated_growth_decomposition]
  exact (main_theorem_17 _ _ (implies_iterate unnamed_ackermann_growth_computability_2.iterated_99_composition)).2.1 unnamed_ackermann_growth_computability_3

theorem and_ackermann_growth_computability : quadratic_extension_genus_formula ∧ valuation_submodule_rank_formula_heights_valuations_kahler :=
  opaque_namespace_conjunction_result integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)

end bounded_height_framework.ackermann_growth_computability
