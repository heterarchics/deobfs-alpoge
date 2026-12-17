import Proofs.modular_form_wronskian_bound
import Proofs.convergent_sequence_bounds
import Proofs.computable_iterated_composition
import Proofs.exterior_power_determinant
import Proofs.kahler_differential_lift
import Proofs.derivation_scalar_restriction
import Proofs.primitive_element_existence

namespace bounded_height_framework.distance_completeness
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties

theorem pole_instance : verification_structure_A where
  wedge := exterior_power_kahler_relation_holds
  evaluation := derivations_injective_exterior_pairing_kahler_differential_scheme_theory_3
  basis := main_V_theorem
  algebraic_dependence_witness_valuation_set_transcendental_membership := primitive_element_exists_kahler_differential_scheme_theory_3
  dual := derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix
  main_result_height_bound_roth_theorem_6 := transcendence_height_bounds.lift_preserves_finiteness
  transfer := transcendence_height_bounds.lift_preservation_main_result_approximation_derivation_extension
  sections := V.bounded_height_number_field_structure.equal_sums_powers_main.main_theorem_lift_preserves_height_bound_2
  computable_pred_prime_specialization := computability_preservation_result

theorem property_of_valuation_wronskian_derivation_main (s : polynomial_conditions_structure) : equal_sums_powers_main :=
  final_composite_result pole_instance s diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.convergent_sequence_result diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.def_convergent_sequence_b_holds

theorem iterated_triple_composition_bounded_by_ackermann_17 (g : ℕ) : iterated_triple_composition_a g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have step_2a5_reduction : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, iterated_99_composition^[i] height_bound_framework_2.iterated_triple_composition_a b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact step_2a5_reduction _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact iterate_bound_for_dominated_function (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (iterate_ack_bound_algebraic_independence_bounding 15 5 g)

end bounded_height_framework.distance_completeness
