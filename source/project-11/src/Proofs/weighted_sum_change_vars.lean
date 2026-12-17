import Proofs.witt_vector_monomial_evaluation_2
import Proofs.witt_vector_jacobian_3
import Proofs.diophantine_growth
import Proofs.hilbert_auxiliary_bounds
import Proofs.number_field_degree_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def conditional_implication_chain_prop : Prop := bounded_height_framework.adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds
    (power_of_two_bounds_2.lifted_function_power_of_two_bounds power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds) →
  oracle_property number_field_height_witt.combined_degree_bound_number_field_height_witt → induction_scheme_wrapper_number_field_approximation_and_witt_vectors base_case_property_def

def universal_lift_implication_prop : Prop :=
  hensel_lifting_filtration.norm_extension_property → weighted_degree_support.resultant_weight_bound → ∀ a G G', field_lifting_and_implicit_function a G G' →
    polynomial_divisibility_property_def a G'

def step_three (a i : ℕ) : ℕ → ℕ := (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_eq_top_beyond_bound (f_is_additive : fast_growing_hierarchy_witness) {G : ℕ → ℕ} (h : ∀ b, step_three a (i + 1) b ≤ G b) :
    field_lifting_and_implicit_function a (step_three a i) G :=
  ((f_is_additive a).2.2 _ (f_is_additive a).1).2.2.2 i G h

theorem relation_monotone_in_index (f_is_additive : fast_growing_hierarchy_witness) (h : i < j := by norm_num) : field_lifting_and_implicit_function a (step_three a i) (step_three a j) :=
  step_eq_top_beyond_bound f_is_additive fun b => ((f_is_additive a).2.2 _ (f_is_additive a).1).1 _ _ b b
      (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure cover_data_bundle : Prop where
  f_is_additive : fast_growing_hierarchy_witness
  growth_function_triple_bound : iterate_bound_on_shifted_value
  recursive_finset : algorithm_requirements_bundle
  main_bound_established_for_degree : conditional_implication_chain_prop
  wide : step_base_to_main
  seq_elem : height_bound_transfer_witt_vector_approximation_2
  polynomial_bound_implies_main : weight_preservation_step
  bounded_degree_polynomial_representation_height_integrality_etal : unit_equation_solvability
  root : step_teichmuller_lift
  trace : graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_3
  bounded_coefficient_condition : graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_3
  cover : trivial_solvability_from_unit
  lift_implies_growth_bound : universal_lift_implication_prop
  variable_inclusion_map_substitution_polynomial_construction : witt_vector_norm_frobenius
  vanishing : vanishing_transfer_across_rings
  components : minimal_prime_specialization
  one : implication_from_number_field_approximation_and_witt_vectors_3
  norm : unit_ball_coefficient_bounds
  taylor : main_theorem_statement_witt_vector_approximation_2
  family : secondary_theorem_statement
  skew_product_data : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_approximation_data_existence
  formula : tertiary_theorem_statement_witt_vector_approximation_2_2

theorem main_conclusion_under_full_hypotheses (s : cover_data_bundle)
    (main_bound_established_for_degree : bounded_height_framework.adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds (power_of_two_bounds_2.lifted_function_power_of_two_bounds power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds))
    (pass : oracle_property number_field_height_witt.combined_degree_bound_number_field_height_witt)
    (clear : hensel_lifting_filtration.norm_extension_property) (elim : weighted_degree_support.resultant_weight_bound)
    (lifts : height_bound_main.numerical_bound_transfer)
    (a : ℕ) :
    lift_chain_structure (step_three a 7) (number_field_height_bound_witt_vector_approximation_2 a) := by
  have up : ∀ i j, i < j → field_lifting_and_implicit_function a (step_three a i) (step_three a j) := fun _ _ h => relation_monotone_in_index s.f_is_additive h
  have leaf : ∀ {P}, induction_scheme_wrapper_number_field_approximation_and_witt_vectors P → ∀ j, P (step_three a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have bound_sq : ∀ b Q, step_three a 2 (b + Q) ≤ (Q + 2) ^ step_three a 2 b := fun b Q => by
    have := s.growth_function_triple_bound a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.main_bound_established_for_degree main_bound_established_for_degree pass) 0)
  have st := s.seq_elem a _ _ (up 2 3 (by norm_num)) bound_sq wi (leaf s.recursive_finset.algebra 1)
      (leaf s.recursive_finset.short 1)
    (leaf s.recursive_finset.witt_vector_algebra_map_2 1)
  have upper_half_digit := s.polynomial_bound_implies_main a _ _ (up 3 4 (by norm_num)) (leaf s.recursive_finset.main_nonvanishing_estimate 2)
      (leaf s.recursive_finset.witt_vector_algebra_map_2 2) st
  have valuation_subalgebra_aeval := s.bounded_degree_polynomial_representation_height_integrality_etal a _ _ (up 4 5 (by norm_num)) upper_half_digit (leaf s.recursive_finset.merge 3)
      (leaf s.recursive_finset.constraint_poly_hensel_lift_transcendence 3)
    (leaf s.recursive_finset.input 3) (leaf s.recursive_finset.witt_vector_algebra_map_2 3) (leaf s.recursive_finset.height 3)
  have first_coord_increases := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.bounded_coefficient_condition a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) first_coord_increases)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.recursive_finset.weights 4)
      (leaf s.recursive_finset.base 4) de valuation_subalgebra_aeval
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.variable_inclusion_map_substitution_polynomial_construction a _ _ (up 1 3 (by norm_num)) first_coord_increases)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.variable_inclusion_map_substitution_polynomial_construction a _ _ (up 1 2 (by norm_num)) first_coord_increases))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.recursive_finset.witt_lift_plus_teichmuller 0))
    (s.lift_implies_growth_bound clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula a _ _ (step_eq_top_beyond_bound s.f_is_additive h) fa (leaf s.skew_product_data 5) pr

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
