import Proofs.iterated_map_growth
import Proofs.modified_derivative_jacobian
import Proofs.diophantine_approximation_transfer

namespace bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding

structure main_result_hypotheses_bundle : Prop where
  f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors
  height : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_from_witness
  root : induction_scheme_wrapper_number_field_approximation_and_witt_vectors parametrized_height_bounds.log_height_bounds_2
  kernel : induction_scheme_wrapper_number_field_approximation_and_witt_vectors growth_function_dominance
  inverse : induction_scheme_wrapper_number_field_approximation_and_witt_vectors resultant_height_bounds_3
  parameters : base_case_implication_number_field_approximation_and_witt_vectors
  factor : alternative_base_case_implication_number_field_approximation_and_witt_vectors_2
  generator : intermediate_field_evaluation
  model : inductive_step_for_symmetry

structure secondary_result_hypotheses_bundle : Prop where
  linear : option_elimination_reduction.noether_lemma_statement
  relation : option_elimination_reduction.schwartz_lemma_statement
  zeros : option_elimination_reduction.implication_chain_base
  rank : option_elimination_reduction.implication_nullstellensatz_to_transfer
  small : option_elimination_reduction.implication_transfer_to_number_field
  transfer : option_elimination_reduction.implication_transfer_to_dichotomy
  degree : goal_from_growth_number_field_approximation_and_witt_vectors_2
  witness : goal_from_growth_number_field_approximation_and_witt_vectors_3
  finite_search_yields_rational_solution : goal_transfer_and_definability
  traces : height_bound_for_integer_solutions
  lintegral_tsum_ite_eq_change_of_vars : schanuel_height_main
  fields : number_field_height_bound

structure two_structure : Prop where
  tangent : induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound
  next : prop_universal_simple_implication
  poly_sub_lift_rel : polynomial_substitution_lift_relations
  mono_degree_tower_prop : main_proposition_conjunction
  power_param : transfer_consequence
  normalized_weyl_element : polynomial_system_normalization_number_field_approximation_and_witt_vectors
  lattice_bounds_conjunction : parameter_inequality_for_approximation
  frames : height_and_growth_bounds
  pseudo_rank_sum : final_implication_number_field_approximation_and_witt_vectors

variable (s : main_result_hypotheses_bundle) (a : ℕ)
include s

theorem successor_preserves_property {P : (ℕ → ℕ) → Prop} (h : induction_scheme_wrapper_number_field_approximation_and_witt_vectors P) (j : ℕ) : P (step_three a (j + 1)) :=
  h a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors s.f_is_additive j.succ_pos)

theorem double_successor_property (j : ℕ) : jacobian_determinant_valuation_bounds a (step_three a (j + 2)) :=
  s.parameters a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) s.f_is_additive (by omega)) (successor_preserves_property s a s.kernel 0)

theorem triple_successor_base_case : growth_function_lower_bounds a (step_three a 3) :=
  s.generator a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) s.f_is_additive) (successor_preserves_property s a s.height 1) (double_successor_property s a 0)
    (s.factor a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) s.f_is_additive) (successor_preserves_property s a s.root 0) (successor_preserves_property s a s.height 0))

theorem quadruple_successor_cover_property (lift : height_bound_framework_2.recursive_height_bound_chain.extension_field_existence) (free : integral_over_ideal.ideal_preservation_property)
    (covers : integral_over_ideal.valuation_transfer_property_polynomial_eliminability) : lift_chain_structure (step_three a 4) (symmetry_extension_statement a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_beyond_bound s.f_is_additive h) (successor_preserves_property s a s.height 2) (double_successor_property s a 1)
    (triple_successor_base_case s a) (successor_preserves_property s a s.inverse 2)

theorem normal_form_power_of_two (t : secondary_result_hypotheses_bundle) (lift : height_bound_framework_2.recursive_height_bound_chain.extension_field_existence) (minpoly : size_bound_class.monic_polynomial_from_mvp)
    (place : derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix) (pm_map_sigma_mul_G_identity : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) :
    iterate_growth_bounds_3 a (step_three a 9) fun g => 2 ^ step_three a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have finite_search_yields_rational_solution := t.finite_search_yields_rational_solution a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) (j := 4) s.f_is_additive)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 4) s.f_is_additive)
    (t.lintegral_tsum_ite_eq_change_of_vars lift a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 3) s.f_is_additive) (successor_preserves_property s a s.height 2) (double_successor_property s a 1)
      (triple_successor_base_case s a) (successor_preserves_property s a s.inverse 2))
    (t.witness place pm_map_sigma_mul_G_identity ext a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) s.f_is_additive)
      (t.degree t.linear minpoly a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) s.f_is_additive))) finite_search_yields_rational_solution.1 finite_search_yields_rational_solution.2

theorem conjunction_of_two_properties_number_field_approximation_and_witt_vectors (u : two_structure) (cut : dual_extension_main_theorem.main_sieve_estimate) (prime_count_in_range : adelic_transcendence_setup.finite_places_bijection.finite_places_bijection_primes)
    (rankOne : adelic_transcendence_setup.weighted_family.nonarchimedean_bounds) (le : height_bound_algebraic_independence.weighted_height_inequality) (gate : ∀ a, main_estimate_number_field_approximation_and_witt_vectors a (step_three a 9))
    (normal : ∀ a, iterate_growth_bounds_3 a (step_three a 9) fun g => 2 ^ step_three a 9 g) : height_bound_with_explicit_error ∧ height_bound_pair_number_field_approximation_and_witt_vectors :=
  have frames := u.frames s.f_is_additive le s.height u.tangent (u.power_param prime_count_in_range rankOne) u.normalized_weyl_element u.lattice_bounds_conjunction fun a =>
    u.mono_degree_tower_prop a (step_three a 9) (relation_between_iterates_number_field_approximation_and_witt_vectors (j := 10) s.f_is_additive).1 (normal a) (gate a)
      (u.next cut a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) s.f_is_additive))
      (u.poly_sub_lift_rel a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) s.f_is_additive) (successor_preserves_property s a s.root 1) (double_successor_property s a 0))
  ⟨frames, u.pseudo_rank_sum frames⟩

end bounded_height_framework.V.four_distinct_indices
