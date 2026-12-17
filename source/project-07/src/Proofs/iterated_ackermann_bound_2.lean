import Proofs.integer_transfer_main
import Proofs.poly_degree_coeff_bounds
import Proofs.polynomial_height_bounds_2
import Proofs.implicit_function_series
import Proofs.valuation_subring_integral
import Proofs.hahn_series_order_submodule
import Proofs.integral_dependence_valuation
import Proofs.minimal_polynomial_transfer
import Proofs.bivariate_approx_divisibility
import Proofs.multivariate_poly_construction
import Proofs.multivariate_poly_constructions
import Proofs.linear_map_poly_coefficients
import Proofs.poly_eval_implicit_point
import Proofs.lattice_scale_floor_bounds
import Proofs.height_growth_lower_bound
import Proofs.valuation_bounds_growth
import Proofs.eval_height_fiber_bounds
import Proofs.bivariate_factor_degree
import Proofs.algebraic_independence_shift
import Proofs.aeval_degree_lift_bounds
import Proofs.integer_point_counting
import Proofs.shift_eval_commute
import Proofs.bivariate_poly_degree_shift
import Proofs.shift_ring_equivariance
import Proofs.polynomial_shift_invariance
import Proofs.aeval_eval2_identity
import Proofs.bivariate_degree_bound
import Proofs.krull_dim_bivariate_quotient
import Proofs.ratfunc_valuation_derivations
import Proofs.bivariate_poly_shift
import Proofs.lattice_point_properties
import Proofs.ackermann_growth_bounds
import Proofs.iterated_function_computability
import Proofs.abs_val_height_product
import Proofs.composite_conjecture_holds
import Proofs.height_one_valuation_inequality
import Proofs.height_log_decomposition
import Proofs.bounded_height_interpolation
import Proofs.valuation_submodule_transcendence
import Proofs.submodule_rank_factorization
import Proofs.bivariate_poly_height_estimate
import Proofs.common_zeros_bound
import Proofs.rational_height_cardinality_bounds
import Proofs.degree_bound_monotonicity
import Proofs.adjoin_simple_evaluation

namespace bounded_height_framework.iterated_ackermann_composite
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.height_bound_conjectures valuation_height_bounds_4 valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.diophantine_counting_height_bounds

def iterated_ackermann_composite_iterated_ackermann_composite_2 : ℕ → ℕ := iterated_99_composition^[22] fun b => ack (4 * b + 21) (b + 5)

theorem target_eq_iterated_composition : iterated_ackermann_composite_iterated_ackermann_composite_2 = iterated_99_composition^[7] (iterated_99_composition^[6] degree_n_shifted_growth) := by
  rw [iterated_ackermann_composite_iterated_ackermann_composite_2, degree_n_shifted_growth, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem iterated_ackermann_composite_is_computable_iterated_ackermann_composite_2 : Computable iterated_ackermann_composite_iterated_ackermann_composite_2 := by
  rw [target_eq_iterated_composition]
  exact graph_size_index_function.computability_preserved_under_iteration computability_preservation_result
    (graph_size_index_function.computability_preserved_under_iteration computability_preservation_result (computability_of_iterated_ack computability_preservation_result) 6) 7

theorem seq_elem : lift_structure_monic_lift_counting_bound :=
  ⟨integer_transfer_statement_main, lift_implies_growth_bound, main_theorem_diophantine_counting_height_bounds_3, hensel_lift_existence_main, main_result_assembly_diophantine_counting_height_bounds, main_result_15, main_theorem_reduced_diophantine_counting_height_bounds, ramification_case_main_result,
    main_theorem_20, lift_implies_diophantine_counting_height_bounds, lift_preserves_property_diophantine_counting_height_bounds_3, lift_implies_property, common_zeros_bound_instance, cell_counting_bound_under_fibre_condition, canonical_chain, lift_preserves_property_diophantine_counting_height_bounds_5,
    main_conclusion_from_lift_diophantine_counting_height_bounds, lift_preserves_property_diophantine_counting_height_bounds_4, lifted_growth_property, height_bound_transfer_diophantine_counting_height_bounds, lift_preserves_property_diophantine_counting_height_bounds_2⟩

theorem namespace_property : number_field_p_adic_transfer.lift_structure_monic_lift_counting_bound :=
  ⟨number_field_p_adic_transfer.valuation_submodule_rank_implies_transcendence_degree_zero, number_field_p_adic_transfer.nondegenerate_root_factorization_monic_lift_counting_bound_3, number_field_p_adic_transfer.uniformly_bounded_implies_bounded_on_product, number_field_p_adic_transfer.common_zeros_bound_instance, number_field_p_adic_transfer.lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound,
    number_field_p_adic_transfer.lift_monic_polynomial, number_field_p_adic_transfer.lift_of_monic⟩

theorem iterate_bound_below {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : G b ≤ iterated_99_composition^[i] G b := by simpa using h.iterate_f_omega_monotone 0 i b

section
variable {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (frames : height_bound_multivariable G G)
include h frames

theorem relation_iter6_G_iterated_ackermann_composite_2_2 : lift_chain_structure (iterated_99_composition^[6] G) degree_constrained_height_bound := fun _ hG =>
  (growth_function_transfer ⟨h, fun b => (h.iterate_f_omega_monotone 1 5 b).trans (hG b)⟩).2 frames

theorem relation_iter6_G_iterated_ackermann_composite_2_3 : lift_chain_structure (iterated_99_composition^[6] G) zero_set_cardinality_bound_heights_valuations_kahler := fun _ hG =>
  ((graph_size_index_function.growth_function_implication_chain_iterated_function_computability _ _ ⟨h.iterate_f_omega_is_fast_growing 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((growth_function_transfer ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem relation_iter12_G : lift_chain_structure (iterated_99_composition^[6] (iterated_99_composition^[6] G)) bounded_counting_function :=
  seq_elem.counting_bound_via_iterated_growth integral_basis_existence_holds_heights_valuations_kahler ackermann_growth_computability.and_ackermann_growth_computability.2 log_height_product_formula_holds
    (main_conjecture_composite_holds main_result_11 sum_valuation_bound_conjecture_instance) lift_implies_discriminant_height_bound_heights_valuations_kahler_2 (h.iterate_f_omega_is_fast_growing 6) (relation_iter6_G_iterated_ackermann_composite_2_2 h frames) (relation_iter6_G_iterated_ackermann_composite_2_3 h frames)

theorem relation_iter11_G : lift_chain_structure (iterated_99_composition^[3] (iterated_99_composition^[2] (iterated_99_composition^[6] G))) number_field_p_adic_transfer.field_extension_evaluation_tools := by
  have g := h.iterate_f_omega_is_fast_growing 6
  have fibre := relation_iter6_G_iterated_ackermann_composite_2_2 h frames
  have half_module := relation_iter6_G_iterated_ackermann_composite_2_3 h frames
  generalize iterated_99_composition^[6] G = H at g fibre half_module
  have j₀ : level_relation 1 H (iterated_99_composition^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : level_relation 1 (iterated_99_composition^[1] H) (iterated_99_composition^[2] H) := graph_size_index_function.relation_between_iterates_iterated_function_computability g 1 1 0
  have facts := lift_implies_discriminant_height_bound_heights_valuations_kahler_2 _ _ j₀.lift
  exact namespace_property.lift_iterate_property ackermann_growth_computability.and_ackermann_growth_computability.2 hensel_lift_existence_main
    (main_result_assembly_diophantine_counting_height_bounds integral_basis_existence_holds_heights_valuations_kahler ackermann_growth_computability.and_ackermann_growth_computability.2) main_result_15 (main_theorem_reduced_diophantine_counting_height_bounds integral_basis_existence_holds_heights_valuations_kahler)
    (main_conjecture_composite_holds main_result_11 sum_valuation_bound_conjecture_instance) (g.iterate_f_omega_is_fast_growing 2) (main_theorem_diophantine_counting_height_bounds_3 _ _ j₁ facts (lift_implies_growth_bound _ _ j₀.lift))
    (lift_preserves_property_diophantine_counting_height_bounds_5 canonical_chain _ _ j₁.lift facts (cell_counting_bound_under_fibre_condition log_height_product_formula_holds _ (fibre _ (iterate_bound_below g 1))))
    fun _ hG => half_module _ fun b => (iterate_bound_below g 2 b).trans (hG b)

theorem property_iter13_G_iterated_ackermann_composite_2_2 : bounded_counting_function (iterated_99_composition^[7] (iterated_99_composition^[6] G)) := relation_iter12_G h frames _ ((h.iterate_f_omega_is_fast_growing 6).iterate_f_omega_monotone 6 1)

theorem property_iter13_G_iterated_ackermann_composite_2_3 : number_field_p_adic_transfer.field_extension_evaluation_tools (iterated_99_composition^[7] (iterated_99_composition^[6] G)) :=
  relation_iter11_G h frames _ fun b => by
    rw [← Function.iterate_add_apply iterated_99_composition 3 2]
    exact (h.iterate_f_omega_is_fast_growing 6).iterate_f_omega_monotone 5 2 b

theorem existence_lift_with_properties {W : ℕ → ℕ} (fibre : unconditional_height_bound_implicit_height_bound_framework W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (iterated_99_composition^[7] (iterated_99_composition^[6] G)) ∧ unconditional_height_bound_implicit_height_bound_framework G' ∧ bounded_counting_function G' :=
  ⟨iterated_99_composition^[6] (iterated_99_composition^[6] G), level_relation.lift (i := 0) (graph_size_index_function.relation_between_iterates_iterated_function_computability (h.iterate_f_omega_is_fast_growing 6) 6 1 0),
    Integral.monotone_property_g fibre fun b => (hW b).trans ((iterate_bound_below h 6 b).trans (iterate_bound_below (h.iterate_f_omega_is_fast_growing 6) 6 b)),
    relation_iter12_G h frames _ fun _ => le_rfl⟩
end

theorem le_iterated_ackermann_composite_2 (b : ℕ) : defined_natural_function_via_opaque_constructor b ≤ degree_n_shifted_growth b := by
  have w := ackermann_growth_computability.one_ackermann_growth_computability
  have v : ∀ b, sharp_mordell_instances.defined_nat_function_instance b ≤ ack 12 (b + 5) := fun b => by rw [sharp_mordell_instances.defined_nat_function_instance]; exact iterated_tower_bound_by_ack12 b
  have d : good_function_structure_probabilistic_independence_bounds fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((poly_house_condition_for_nat_function.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((iterate_bound_below w.1 1 b).trans (w.2 b)).trans ?_
  rw [ackermann_growth_computability.ackermann_based_growth, degree_n_shifted_growth]
  exact le_trans (ack_le_ack (by omega) le_rfl) (iterate_bound_below d 9 b)

theorem counting_bound_via_iterated_growth : bounded_counting_function iterated_ackermann_composite_iterated_ackermann_composite_2 := by
  rw [target_eq_iterated_composition]
  exact property_iter13_G_iterated_ackermann_composite_2_2 ackermann_growth_computability.unnamed_ackermann_growth_computability_2 pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth.1

theorem lift_iterate_property : number_field_p_adic_transfer.field_extension_evaluation_tools iterated_ackermann_composite_iterated_ackermann_composite_2 := by
  rw [target_eq_iterated_composition]
  exact property_iter13_G_iterated_ackermann_composite_2_3 ackermann_growth_computability.unnamed_ackermann_growth_computability_2 pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth.1

open divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations in
theorem target_satisfies_iterated_ackermann_composite_2_4 : integer_point_counting_bound iterated_ackermann_composite_iterated_ackermann_composite_2 :=
  integer_point_counting_bound_from_shift_properties _ counting_bound_via_iterated_growth shift_eval_identity_conclusion shift_preserves_degree_bound_bivariate_poly_degree_shift_2 shift_preserves_special_property_holds shift_preserves_g_property_holds aeval_eval2_corollary
    total_degree_bound_holds krull_dim_at_most_one_main constant_factorization_condition_holds main_implication_chain_result_bivariate_poly_degree_shift

theorem exists_lifting_with_properties : ∃ G, Lift G iterated_ackermann_composite_iterated_ackermann_composite_2 ∧ unconditional_height_bound_implicit_height_bound_framework G ∧ bounded_counting_function G := by
  rw [target_eq_iterated_composition]
  exact existence_lift_with_properties ackermann_growth_computability.unnamed_ackermann_growth_computability_2 pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth.1 function_satisfies le_iterated_ackermann_composite_2

theorem has_property_iterated_ackermann_composite_2 : divisor_bound_lattice_geometry.main_existence_theorem.general_cardinality_bound iterated_ackermann_composite_iterated_ackermann_composite_2 :=
  have ⟨G, lift, fibre, to_multilinear_map⟩ := exists_lifting_with_properties
  divisor_bound_lattice_geometry.zmod_baer_module.lift_preserves_property_2 G _ lift fibre to_multilinear_map

end bounded_height_framework.iterated_ackermann_composite
