import Proofs.algebraic_integrality_conjugates
import Proofs.bounded_field_degree_2
import Proofs.inductive_growth_conjugacy
import Proofs.submonoid_cardinality_result
import Proofs.galois_module_property
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
open expressible_by_small_shifted_circuit (scaling_factor_existence conjugates_finite)
variable {p n : ℕ} {δ : sq_matrix n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (rat : galois_module_property) (leaf_2 : loc_global_hypotheses) (adic_cover_finite_subcover : commutator_finding_property) (property_downward : condition_level_10_p_adic_valuation_galois_2)
include gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound grp red rat leaf_2 adic_cover_finite_subcover property_downward
theorem condition_level_16_main_from_hypotheses (cn : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.property_with_bound) (galois_span : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.subgroup_construction_prop) (approximation_main_estimate : auxiliary_field_reduction) : condition_level_16_main :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, basis_coordinate_bound⟩ := red D C g s
  obtain ⟨abs_le_one_cases, -, rational_inner_product_under_cubic_eigenvalue⟩ := rat D C g s
  obtain ⟨main_result_step_three, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g s
  obtain ⟨linear_bound_coefficient, -, fin⟩ := group_theoretic_result grp red rat leaf_2 D C g s
  obtain ⟨main_result_final, no_divides_two_pow_l_plus_one, property_downward⟩ := property_downward D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3 < p) => cn D C p e (by omega) c1 c2 abs_le_one_cases main_result_step_three linear_bound_coefficient (grp' p e eg (by omega))
    (basis_coordinate_bound p e eg (by omega)) (rational_inner_product_under_cubic_eigenvalue p e eg (by omega)) (adic_cover_finite_subcover p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + abs_le_one_cases + 2 * main_result_step_three + linear_bound_coefficient + main_result_final + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r bound_iterated k_leq_R_bound =>
    galois_span D C p e (by omega) _ c1 c2 main_result_final (approximation_main_estimate D _ s g.tower_one_lower_bound).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (basis_coordinate_bound p e eg (by omega)) no_divides_two_pow_l_plus_one
      (property_downward p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r bound_iterated k_leq_R_bound _ (by omega)⟩
theorem condition_level_16_with_parameters_from_hypotheses (cn : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.property_with_bound) (galois_span : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.main_inductive_step_prop) (approximation_main_estimate : auxiliary_field_reduction) : condition_level_16_with_parameters :=
  fun r₀ c₁ height_zero_real _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, basis_coordinate_bound⟩ := red D C g s
  obtain ⟨abs_le_one_cases, -, rational_inner_product_under_cubic_eigenvalue⟩ := rat D C g s
  obtain ⟨main_result_step_three, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g s
  obtain ⟨linear_bound_coefficient, -, fin⟩ := group_theoretic_result grp red rat leaf_2 D C g s
  obtain ⟨main_result_final, no_divides_two_pow_l_plus_one, property_downward⟩ := property_downward D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3 < p) => cn D C p e (by omega) c1 c2 abs_le_one_cases main_result_step_three linear_bound_coefficient (grp' p e eg (by omega))
    (basis_coordinate_bound p e eg (by omega)) (rational_inner_product_under_cubic_eigenvalue p e eg (by omega)) (adic_cover_finite_subcover p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D.n) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun z : ℕ => fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.recurrence_seq D.n (fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) = z :=
    .intro _ (b := by unfold fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.recurrence_seq fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.cast_vec_to_field fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.vec_to_int fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.factorial_power_bound_inductive_growth_and_conjugacy_bounds fast_growing_bounds_algebraic.evaluation_dense_subset.K; infer_instance) rfl
  exact ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + 3 + (c₁ + (1 + (2 * main_result_step_three + linear_bound_coefficient + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    galois_span D C p e (by omega) _ c2 main_result_final r₀ c₁ _ (approximation_main_estimate D _ s g.tower_one_lower_bound).1 (k p e eg (by omega)) (basis_coordinate_bound p e eg (by omega)) (property_downward p e eg (by omega)) height_zero_real
      (hz ▸ Nat.le_add_left _ _)⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
