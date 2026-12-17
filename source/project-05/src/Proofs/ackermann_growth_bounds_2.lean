import Proofs.uniform_domain_existence
import Proofs.valuation_unit_existence
import Proofs.valuation_counting_lift
import Proofs.lift_height_bound_transfer
import Proofs.height_growth_lift
import Proofs.counting_lift_monotonicity
import Proofs.iterated_growth_height
import Proofs.height_discriminant_bounds_5
import Proofs.growth_bound_transfer
import Proofs.convergent_sequence_bounds
import Proofs.computable_height_bounds_8

namespace bounded_height_framework.ackermann_growth_bounds_2
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.derivation_valuation_main bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

theorem pole_instance : derivation_valuation_main.verification_structure_A where
  pole := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2
  dual := derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix
  ext := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2
  main_result_height_bound_roth_theorem_6 := transcendence_height_bounds.lift_preserves_finiteness
  root := transcendence_height_bounds.main_theorem_30
  minpoly := transcendence_height_bounds.lift_preserves_minpoly_degree_bound
  factor := transcendence_height_bounds.lift_preserves_factorization_transcendental
  instance_construction_discriminant_height_main := transcendence_height_bounds.main_result_60 main_implication_framework.root_valuation_transfer_holds main_implication_framework.polynomial_coefficient_valuation_bound_holds main_implication_framework.critical_point_valuation_existence_derivation_valuation_extension_3
  computable_pred_prime_specialization := computability_preservation_result

theorem iterate_bound_by_ackermann_ackermann_growth_bounds_5 (i g : ℕ) : iterated_99_composition^[i] iterated_triple_composition_a g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have step_2a5_reduction : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, iterated_99_composition^[i] iterated_triple_composition_a b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact step_2a5_reduction _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact iterate_bound_for_dominated_function (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (iterate_ack_bound_algebraic_independence_bounding _ 5 g)

theorem bound_by_ackermann_ackermann_growth_bounds_5_2 (g : ℕ) : iterated_growth_fn_1 g ≤ ack 17 (g + 5) := iterate_bound_by_ackermann_ackermann_growth_bounds_5 3 g

theorem bound_by_ackermann_ackermann_growth_bounds_5_3 (g : ℕ) : error_bound_function_2 g ≤ ack 18 (g + 5) := by
  have h := iterate_bound_by_ackermann_ackermann_growth_bounds_5 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open height_bound_counting_lift in
theorem structure_properties (s : composite_hypothesis_structure_bivariate_transcendence_valuation) : derivation_valuation_main.equal_sums_powers_main ∧ computable_height_bounds_3 :=
  have l := piSum_of_families transcendence_height_bounds.lift_preserves_finiteness transcendence_height_bounds.lift_preservation_main_result_approximation_derivation_extension V.bounded_height_number_field_structure.equal_sums_powers_main.main_theorem_lift_preserves_height_bound_2 computability_preservation_result
    trivial_pair_integrality_implies_good_auxiliary_existence lift_preserves_main_counting_bound lift_preserves_implications_height_bound_counting_lift_2 lift_preserves_counting_bounds_height_bound_counting_lift_2 lift_product_to_zero_form_height_bound_counting_lift_2 point_count_condition_holds lift_combines_bounds_to_main_result
  have h := final_composite_result pole_instance s (l.1 convergent_sequence_result) (l.2 def_convergent_sequence_b_holds) convergent_sequence_result def_convergent_sequence_b_holds
  ⟨h, computable_height_bounds_from_inputs convergent_sequence_result def_convergent_sequence_b_holds h⟩

theorem triple_property_from (h : derivation_valuation_main.equal_sums_powers_main) : diophantine_approximation_height_bounds.pointwise_linear_growth_bound ∧ diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds ∧ diophantine_approximation_height_bounds.height_bound_conjecture_diophantine_approximation_height_bounds :=
  ⟨bivariate_bound_implies_linear_growth _ h.1.2.2.1, growth_condition_implies_affine_slope_bound _ h.2.2.1, growth_condition_implies_height_bound_derivation_valuation_main _ h.1.2.2.2⟩

end bounded_height_framework.ackermann_growth_bounds_2
