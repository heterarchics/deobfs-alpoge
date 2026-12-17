module
public import Proofs.valuation_wronskian_properties
public import Proofs.lift_induction_assembly

@[expose] public section

namespace bounded_height_framework.distance_completeness
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties

structure verification_structure_A : Prop where
  wedge : exterior_power_kahler_relation
  evaluation : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2
  basis : derivations_basis_exists
  algebraic_dependence_witness_valuation_set_transcendental_membership : primitive_element_exists_kahler_differential_scheme_theory_2
  dual : derivation_logarithmic_matrix.existence_dual_derivations
  main_result_height_bound_roth_theorem_6 : transcendence_height_bounds.lift_preserves_property_a_approximation_derivation_extension
  transfer : transcendence_height_bounds.lift_preserves_property_h_approximation_derivation_extension
  sections : parametrized_height_bounds.valuation_homomorphism_properties
  computable_pred_prime_specialization : computability_preservation_algebraic_independence_bounding

structure polynomial_conditions_structure : Prop where
  prod_ideal_val_bnds : product_ideal_valuation_bounds
  deriv_sq_zero : derivation_square_zero_extension
  adic_completion_derivation_2 : adic_completion_derivation
  prime_ideal_contain : prime_ideal_tensor_containment
  derivation_nonsingular : wronskian_injective_selection
  localFrame : derivation_witness_decomposition
  centre : valuation_subring_point_existence
  bounded_rational_finite_set : germ_units
  psi_eval_dense_set_cover_map : affine_open_ring_hom
  valuation_subring_construction_2 : valuation_subring_construction
  matrix_derivations : matrix_actions_and_derivations
  parameters : local_ring_kahler_differentials
  rank : module_rank_equals_dimension
  deriv_val_compat : main_theorem_full
  adjoin_closure : main_theorem_simplified
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem
  nonarch_root_bounds : nonarchimedean_root_bounds
  height_sum_diophantine_approximation_framework_2_2 : frames_log_sum_bounds
  bound_fn_props : germ_implication_e
  alg_indep_degree_bounds : lift_preserves_property_8
  valuation_approx_bounds_2 : germ_implication_f
  genericPoint : valuation_stalk_construction
  deriv_det_approx : relation_1_preserves_property
  dualBasis : transcendence_basis_derivation
  bounded_dep_monotonicity : lift_preserves_property_5
  diophantine_bound_diagonal_specialization : schwarz_lemma_height_bounds
  adic_val_bound : adic_valuation_degree_bound
  alg_indep_inversion_adjoin_2 : alg_indep_inversion_adjoin
  trace_multiplicative_bound : implication_a_to_c
  atlas : implication_to_covering
  trans_basis_degree : transcendence_basis_filtration_degree
  adjoin_element_norm_bound_valuation_wronskian_derivation_main_3 : finite_place_norm_bound
  germ_to_function_field : affine_open_covering_property
  height_bound_implies_opaque_proposition : implication_single_b
  integrality_bounds : implication_single_c
  generic_point_regularity : proper_closed_generic_point_regularity
  placesOver : place_conductor_norm_2
  height_norm_estimate : height_norm_convergence_estimate
  conjunction_of_three_height_bounds_height_bound_roth_theorem : height_bound_norm_decomposition

theorem iterated_function_convergence (k : verification_structure_A) (s : polynomial_conditions_structure) {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (iterate_satisfies_property : lift_chain_structure G strong_growth_condition) :
    simplified_dichotomy (iterated_99_composition (iterated_99_composition G)) ∧ estimate_multiplicative_error (iterated_99_composition (iterated_99_composition G)) ∧
      (lift_chain_structure G weighted_family.pair_height_bound_height_bounds_transfer → estimate_with_error_G (iterated_99_composition (iterated_99_composition G))) := by
  have basis := s.matrix_derivations s.bounded_rational_finite_set
  have frame := s.deriv_val_compat (s.localFrame s.prod_ideal_val_bnds s.deriv_sq_zero s.adic_completion_derivation_2
    s.prime_ideal_contain s.derivation_nonsingular) s.valuation_subring_construction_2 basis s.parameters s.rank k.wedge
  have cr : lift_chain_structure (iterated_99_composition G)^[99 ^ 0] derivation_wronskian_in_arrangement := h₀.lift_base_case fun _ h =>
    s.deriv_det_approx frame s.rank k.evaluation _ _ h (iterate_satisfies_property _ fun _ => le_rfl).monomial_instance.1
  have up : ∀ {P}, lift_chain_structure G P → lift_chain_structure (iterated_99_composition G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.G_le_f_omega b).trans (h' b)
  have drop_prefix_x := up iterate_satisfies_property
  have h₁ := h₀.iterated_99_composition
  generalize iterated_99_composition G = H at cr up drop_prefix_x h₁
  have f_is_additive : ∀ i, has_nat_size.entropy_admissibility H^[99 ^ i] := fun i => (drop_prefix_x.at h₁ i (Nat.zero_le i)).monomial_instance.1
  have ce := h₁.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have witt_vector_iterated_verschiebung := h₁.lift_induction_step 0 fun _ h => k.transfer _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.1
  have hs := h₁.lift_induction_step 0 fun _ h =>
    k.sections _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.2.1 (drop_prefix_x.at h₁ 0).sum_of_heights_height_bounds_special_sets
  have gp := h₁.lift_induction_step 0 fun _ h => s.genericPoint _ _ h (f_is_additive 0)
  have pt := h₁.lift_induction_step 1 fun _ h => s.nonarch_root_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (witt_vector_iterated_verschiebung.at h₁ 1)
  have mono_product_construction := h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).2 (drop_prefix_x.at h₁ 1).height_upper_bound_holds
  have fa := h₁.lift_induction_step 2 fun _ h => s.bound_fn_props s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have twisted_action_on_triple := h₁.lift_induction_step 2 fun _ h => s.alg_indep_degree_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (pt.at h₁ 2)
  have hb := h₁.lift_induction_step 2 fun _ h => s.valuation_approx_bounds_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have span_2 := h₁.lift_induction_step 2 fun _ h => s.bounded_dep_monotonicity s.nonempty_extension_existence_valuation_ideal_multiplicative_properties s.centre _ _ h (f_is_additive 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.diophantine_bound_diagonal_specialization s.nonempty_extension_existence_valuation_ideal_multiplicative_properties (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.adjoin_closure s.valuation_subring_construction_2 basis k.wedge) _ _ (h₁.lift_from_iterate_dominates 3 (h₁.pow_99_iterate_bounded_by_f_omega (by norm_num))) (f_is_additive 3)
    (gp.at h₁ 3) (span_2.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (twisted_action_on_triple.at h₁ 3) (hb.at h₁ 3)
  refine ⟨span_2 _ (h₁.pow_99_iterate_bounded_by_f_omega (by norm_num)), top.2 (mono_product_construction.at h₁ 3), fun invariant_2 => top.1 ?_⟩
  exact (h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).1 ((up invariant_2).at h₁ 1)).at h₁ 3

theorem final_composite_result (k : verification_structure_A) (s : polynomial_conditions_structure) (w : def_convergent_sequence_a) (e : def_convergent_sequence_b) : equal_sums_powers_main := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := iterated_function_convergence k s w.1 w.2.2
  have b := iterated_function_convergence k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold equal_sums_powers_main iterated_triple_composition_b iterated_triple_composition_a
  rw [two, two]
  exact ⟨⟨k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).height_upper_bound_holds⟩,
    k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ w.2.1), a.2.1, a.1⟩

theorem consequences_of_combined_bound_conclusion (k : verification_structure_A) (s : polynomial_conditions_structure) (h : equal_sums_powers_main) :
    height_bound_with_degree_valuation_wronskian_derivation_main_2 ∧ height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2 ∧ height_bound_with_sum_divisor_valuation_wronskian_derivation_main_2 ∧ height_bound_pair_of_divisors_valuation_wronskian_derivation_main_2 ∧ height_bound_universal := by
  have atlas := s.atlas k.algebraic_dependence_witness_valuation_set_transcendental_membership s.psi_eval_dense_set_cover_map s.bounded_rational_finite_set (s.matrix_derivations s.bounded_rational_finite_set)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.adjoin_element_norm_bound_valuation_wronskian_derivation_main_3 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties
  have of := s.height_norm_estimate s.nonempty_extension_existence_valuation_ideal_multiplicative_properties atlas
    (s.trans_basis_degree (s.trace_multiplicative_bound s.adic_val_bound s.alg_indep_inversion_adjoin_2) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.height_bound_implies_opaque_proposition s.nonempty_extension_existence_valuation_ideal_multiplicative_properties poly s.germ_to_function_field) s.generic_point_regularity _ h.2.2.2
  have pr := s.conjunction_of_three_height_bounds_height_bound_roth_theorem s.nonempty_extension_existence_valuation_ideal_multiplicative_properties (s.integrality_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties) s.generic_point_regularity (s.placesOver s.nonempty_extension_existence_valuation_ideal_multiplicative_properties)
  have invariant_2 := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨invariant_2, weak, (pr.1 invariant_2).1, (pr.1 invariant_2).2, pr.2 weak⟩

end bounded_height_framework.distance_completeness
