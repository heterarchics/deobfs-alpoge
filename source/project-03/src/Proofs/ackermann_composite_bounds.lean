import Proofs.ackermann_iterate_bounds_3
import Proofs.exp_summable_theta_period
import Proofs.ball_containment_poly_bound
import Proofs.iterate_lift_bounds
import Proofs.constant_substitution_determinant
import Proofs.poly_approximation_vanishing
import Proofs.admissible_structure_existence
import Proofs.derivation_coordinate_vanishing
import Proofs.det_column_update
import Proofs.sum_distributivity_frobenius
import Proofs.weighted_homogeneous_eval_2
import Proofs.dual_number_ring_hom
import Proofs.determinant_factorization_eval
import Proofs.height_lift_bound
import Proofs.char_zero_admissible
import Proofs.growing_function_iterate
import Proofs.twist_data_group
import Proofs.iterated_height_bound
import Proofs.nonvanishing_character_lift
import Proofs.valuation_approximation_2
import Proofs.lift_preserves_field_extension_height
import Proofs.jacobian_derivations_transcendence
import Proofs.conditional_implication_chain
import Proofs.gaussian_theta_determinant
import Proofs.transfer_existence_result
import Proofs.theta_shifted_eval
import Proofs.matrix_polynomial_substitution
import Proofs.derivation_transfer
import Proofs.lift_multiplicative_bound
import Proofs.box_twist_inductive_property
import Proofs.ideal_degree_monotonicity
import Proofs.aeval_valuation_submodule
import Proofs.symmetric_matrix_determinant
import Proofs.frobenius_derivation_formula
import Proofs.determinant_polynomial_bound
import Proofs.aeval_tangent_approximation
import Proofs.irreducibility_implication
import Proofs.spectrum_fundamental_id
import Proofs.bilinear_operator_lift
import Proofs.valuation_subring_divisibility
import Proofs.lift_matrix_rank_height
import Proofs.integral_closure_jacobian
import Proofs.gaussian_sum_identities
import Proofs.height_inequality_chain
import Proofs.height_degree_monotonicity
import Proofs.phase_determinant_factorization
import Proofs.iterate_norm_growth_bounds
import Proofs.log_height_determinant

namespace bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation bounded_height_framework.recursive_bound_theorems.effective_height_bound_results matrix_quadratic_forms
open scoped Nat

theorem integrated_step_function_additivity_ackermann_iterate_bounds_3 : single_map_equivalence_data.main_theorem_structure_entropy_axioms_and_sumset_bounds where
  f_is_additive := growth_hierarchy_axioms_holds
  diagonal := genus2_frame_multiplicativity_gaussian_theta_transformations_2
  invertible := main_theorem_43
  volume := main_result_25
  form := main_theorem_export_reexport
  height_nonvanishing := lift_preserves_bilinear_to_target_admissible_structure_main_existence_2
  point := main_conjunction_holds_admissible_structure_main_existence
  chain := derivation_frobenius_formula_main
  minor := height_one_spectrum_fundamental_identity_admissible_structure_main_existence
  truncation_submodule := opaque_main_implication
  galois_interpolation_main := main_theorem_polynomial_divisibility_valuation_bound
  triple_from_pair := valuation_approximation_unconditional
  projection := third_implication_holds
  levelZero := fourth_implication_in_irreducibility_chain
  sections := main_public_theorem
  kernel := main_result_108
  gauss_norm := lift_preserves_field_extension_height_bound
  build_monic_poly := lift_preserves_independence_bound_main
  step := threshold_divisor
  all := main_result_admissible_structure_main_existence_3
  evaluation := public_admissible_structure_main_existence
  derivation_transfer_property_public := derivation_transfer_property_public
  reduce_to_single_pivot := main_theorem_wrapper_admissible_structure_main_existence
  shape := main_theorem_12
  change := main_jacobian_pth_power_theorem
  flat := derivation_implies_coordinate_property_admissible_structure_main_existence_3
  rank := coordinate_property_linear_independence_holds
  patch_matrix_derivations := char_zero_admissible_structure_exists
  roots := public_cone_height_bound_main_result
  positivity := lift_preserves_matrix_rank_height
  degree_plus_one_le_val_plus_bound := lift_preserves_existence_root_main
  sized := lift_preserves_scheme_decomposition
  inductive_box_twist_len_property := inductive_box_twist_len_property
  frame_derivation_id := main_theorem_39
  std_index_map := lift_preserves_multiplicative_bound_exported
  complex := algebraic_closure_surjectivity_holds
  points := unconditional_quadruple_implication_result
  top := main_height_bound_public

def composite_nat_function_def : ℕ → ℕ → ℕ := scaled_product_admissible_structure_main_existence growth_bound_expression_admissible_structure_main_existence iterated_growth_function_def

theorem analytic_at_from_hypothesis : base_lift_conditions composite_nat_function_def :=
  base_lift_conditions_hold main_result_86 lift_preserves_fiber_bundle_height_bound lift_preserves_third_property_admissible_structure_main_existence_3 (namespace_declaration_admissible_structure_main_existence transfer_existence_result module_assembly_admissible_structure_main_existence)
    (tower_instance module_assembly_admissible_structure_main_existence) _ _ (main_result_weaker_hypotheses transfer_existence_result) divisibility_condition_holds_for_growth

theorem ackermann_bound_composite (g n : ℕ) : composite_nat_function_def g n ≤ ack 6 (g + n + 5) := by
  have h := ack_iterate_five_derivation_bound (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (ack_iterate_bound_step (c := 100) le_rfl ?_ (by omega)).trans (iterate_ack_bound_algebraic_independence_bounding 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := iterated_function_bound_admissible_structure_main_existence h g n
  have h₂ := (growth_iterate_lower_bound h g).trans (h.lift_iterate_monotone le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold composite_nat_function_def scaled_product_admissible_structure_main_existence
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_operation_two_iterated_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem bounded_by_ackermann_23 : height_bound_property_admissible_structure_main_existence_3 (composed_bound_function_ackermann_iterate_bounds_3 composite_nat_function_def) fun g n M d => ack 23 (g + n + M + d + 5) :=
  ackermann_23_witness_bound integrated_step_function_additivity_ackermann_iterate_bounds_3 analytic_at_from_hypothesis

theorem factorial_ackermann_bound : height_bound_property_admissible_structure_main_existence_3 (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (bounded_by_ackermann_23 g n).2 M hM
    ((Nat.dvd_factorial (bounded_by_ackermann_23 g n).1 (iterate_bound_ack6_to_ack9 ackermann_bound_composite g n)).trans hd)⟩

end bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
