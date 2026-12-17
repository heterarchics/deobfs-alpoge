import Proofs.computable_height_bounds_6
import Proofs.convergent_sequence_bounds
import Proofs.triple_lift_properties
import Proofs.computable_iterated_composition
import Proofs.height_bound_growth_2

namespace bounded_height_framework.computable_bound_ackermann_height
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds bounded_height_framework.height_bound_counting_lift

theorem eventually_membership_bound_and_distance : height_upper_bound_property_with_derivation_valuation := transfer_sections_yield_computable_instance_bounds transcendence_height_bounds.lift_preserves_finiteness transcendence_height_bounds.lift_preservation_main_result_approximation_derivation_extension V.bounded_height_number_field_structure.equal_sums_powers_main.main_theorem_lift_preserves_height_bound_2
  computability_preservation_result convergent_sequence_result

theorem invariant_2 : adelic_transcendence_setup := singleton_case_consequence transcendence_height_bounds.lift_preserves_finiteness transcendence_height_bounds.lift_preservation_main_result_approximation_derivation_extension V.bounded_height_number_field_structure.equal_sums_powers_main.main_theorem_lift_preserves_height_bound_2
  computability_preservation_result def_convergent_sequence_b_holds

theorem computability_and_schmidt_bogomolny_height_bound : computability_and_bound_conjunction := named_bound_implies_computability_and_height_bound derivation_interpolation_data.multinomial_color_sum derivation_interpolation_data.unconditional_height_bound_height_bound_growth_functions_3 sharp_mordell_instances.ring_like_structure_on_relation.ackermann_shifted_elimination_height_bound

theorem bound_by_ackermann_15 (g : ℕ) : bound_function_1 g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have step_2a5_reduction : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (iterate_bound_for_dominated_function (G := iterated_triple_composition_a) (m := 13) (by norm_num) (step_2a5_reduction _ mono step) g).trans (iterate_ack_bound_algebraic_independence_bounding 14 5 g)

end bounded_height_framework.computable_bound_ackermann_height
