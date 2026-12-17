import Proofs.flat_ideal_valuation_transfer
import Proofs.derivation_frame_existence

namespace ideal_saturation_main_theorems

structure diophantine_framework : Prop where
  saturation_axioms_2 : saturation_axioms
  graded_system_axioms_2 : graded_system_axioms
  field_ext_axioms : field_extension_ideal_axioms
  gl_action_axioms_2 : derivation_frame_existence.subst_operational_identities → gl_action_axioms
  gl_action_preserves_val : derivation_frame_existence.subst_operational_identities → saturation_axioms → gl_action_axioms → gl_action_preserves_val_axioms
  implies_derivation_frame : derivation_frame_existence.subst_operational_identities → graded_system_axioms → gl_action_axioms → gl_action_preserves_conditions
  cramer : cramer_rule_determinant
  construct_jacket_instance : combinatorial_structure_probabilistic_independence_bounds_2
  prime_ideal_existence : combinatorial_structure_probabilistic_independence_bounds_2 → prime_ideal_existence_ideal_saturation_main_theorems
  radical : saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → prime_ideal_existence_ideal_saturation_main_theorems → finite_place_integrality
  unit_ratio_nonvanishing : saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → cramer_rule_determinant → combinatorial_structure_probabilistic_independence_bounds_2 → is_denominator
  ideal_char_result : graded_system_axioms → cramer_rule_determinant → characterization_ideal_saturation_main_theorems
  factorial_from_nonvanishing : saturation_axioms → graded_system_axioms → empty_specialization_lifting
  solutions : graded_system_axioms → flatness_lift_property
  free : graded_system_axioms → independent_pair_structure
  uniform_torsion_fixed_property_approximation_spec_factorization : graded_system_axioms → saturation_by_linear_form
  linear_form_implies_saturation : linear_form_saturation_implies_uniform_ideal_saturation_main_theorems_3
  reg : graded_system_axioms → independent_pair_structure → saturation_by_linear_form → linear_form_saturation_implies_uniform_ideal_saturation_main_theorems_3 → is_regular_at_valuation_homogeneous_polynomials_3
  graded_implies_smooth : graded_system_axioms → finite_place_integrality → is_denominator → empty_specialization_lifting → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → property_base_change_ideal_saturation_main_theorems_3
  base_change_property : saturation_axioms → graded_system_axioms → cramer_rule_determinant → finite_place_integrality → characterization_ideal_saturation_main_theorems → empty_specialization_lifting → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → property_base_change_ideal_saturation_main_theorems_3 → property_base_change_ideal_saturation_main_theorems_2
  h_base_change_prop : saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → finite_place_integrality → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → property_base_change_ideal_saturation_main_theorems_2 → property_base_change_ideal_saturation_main_theorems_4
  h_field_invariance : derivation_frame_existence.subst_operational_identities → saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → gl_action_axioms → gl_action_preserves_val_axioms → gl_action_preserves_conditions → property_field_invariance
  prop_finite_descent : saturation_axioms → graded_system_axioms → cramer_rule_determinant → characterization_ideal_saturation_main_theorems → property_finite_descent_ideal_saturation_main_theorems_2
  finite_descent_prop : graded_system_axioms → property_finite_descent_ideal_saturation_main_theorems_3
  dioph_approx_params : saturation_axioms → graded_system_axioms → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → linear_independence_descent
  ideal_char : saturation_axioms → graded_system_axioms → is_denominator → ideal_characterization_by_property
  fin2_decompose : refined_local_solution_data
  divides : combinatorial_structure_probabilistic_independence_bounds_2 → refined_local_solution_data → is_integral_multiple
  local_division : graded_system_axioms → prime_ideal_existence_ideal_saturation_main_theorems → is_integral_multiple → prime_ideal_division_property → local_division_on_variety
  homogeneous_euler_vector_field_2 : graded_system_axioms → finite_place_integrality → local_division_on_variety → homogeneous_euler_vector_field

structure diophantine_hypotheses : Prop where
  subst : derivation_frame_existence.subst_operational_identities
  sat : saturation_axioms
  gen : graded_system_axioms
  field : field_extension_ideal_axioms
  move : gl_action_axioms
  gl_action_preserves_val : gl_action_preserves_val_axioms
  smooth : gl_action_preserves_conditions
  prime_ideal_existence : prime_ideal_existence_ideal_saturation_main_theorems
  radical : finite_place_integrality
  factorial_from_nonvanishing : empty_specialization_lifting
  h_base_change_prop : property_base_change_ideal_saturation_main_theorems_4
  nice : property_field_invariance
  prop_finite_descent : property_finite_descent_ideal_saturation_main_theorems_2
  finite_descent_prop : property_finite_descent_ideal_saturation_main_theorems_3
  dioph_approx_params : linear_independence_descent
  ideal_char : ideal_characterization_by_property

structure diophantine_full_statement_extends_hypotheses : Prop extends diophantine_hypotheses where
  matrix_substitution_polynomial : polynomial_action_properties
  logHeight_sum_bound : d_operator_axioms
  matrix_determinant_polynomial_ideal_saturation_main_theorems : alternating_map_axioms

structure main_axiom_structure : Prop where
  poly_action_props : polynomial_action_properties
  d_operator_axioms_2 : d_operator_axioms
  alt_map_axioms : alternating_map_axioms
  nullstellensatz_exists : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist
  nonvanishing_det : diophantine_full_statement_extends_hypotheses → nonvanishing_det_condition
  valuation_gl_invariance : diophantine_full_statement_extends_hypotheses → valuation_GL_invariance
  fraction_ring_transfer_2 : diophantine_full_statement_extends_hypotheses → fraction_ring_transfer
  h_invariance_props : diophantine_full_statement_extends_hypotheses → valuation_GL_invariance → fraction_ring_transfer → invariance_properties
  tangent : diophantine_full_statement_extends_hypotheses → nonvanishing_det_condition → trivial_square_zero_spec
  implies_unimodular_subst : polynomial_action_properties → derivation_frame_existence.Lift → valuation_reduction
  covering_slice : polynomial_action_properties → derivation_coefficient_control
  base : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.derivation_axioms → valuation_reduction → derivation_coefficient_control → Base
  consistent_selection_sum : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → valuation_GL_invariance → valuation_reduction → derivation_coefficient_control → derivation_frame_existence.finite_cover_valuation_subring → reduction_to_finite_valuation_sets
  analytic_extension_4 : derivation_frame_existence.local_extension_map → analytic_extension_property_ideal_saturation_main_theorems
  extract_coefficient : diophantine_full_statement_extends_hypotheses → analytic_family_derivative_compatibility
  differentiable_function_lipschitz_bound : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound → norm_bound_on_ball
  positive : derivation_frame_existence.gram_determinant_properties → analytic_family_derivative_compatibility → derivation_independence_property
  gl_invariance : diophantine_full_statement_extends_hypotheses → analytic_extension_property_ideal_saturation_main_theorems → analytic_family_derivative_compatibility → derivation_form_gl_invariance
  derivation_coeff_bound : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.gram_determinant_properties → analytic_extension_property_ideal_saturation_main_theorems → analytic_family_derivative_compatibility → derivation_coefficient_bound_derivation_frame_existence
  log_product_decomposition_log_height_infinite_place_bound : derivation_frame_existence.local_extension_map → analytic_family_derivative_compatibility → norm_bound_on_ball → derivation_localization_bound
  valuation_bound_main_statement_holds : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.gram_determinant_properties → derivation_localization_bound → exterior_power_derivations
  core : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → derivation_frame_existence.derivation_axioms → derivation_frame_existence.filter_structure_shift_lift_convexity → derivation_independence_property → derivation_form_gl_invariance → derivation_coefficient_bound_derivation_frame_existence → exterior_power_derivations → derivation_frame_existence.existence_of_good_subalgebras →
    valuation_bound_with_derivations_derivation_frame_existence → Core
  variant_with_algebraic_independence_2 : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → derivation_frame_existence.derivation_axioms → Core → variant_with_algebraic_independence
  transcendence_degree_valuation_existence_holds : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.derivation_axioms → derivation_coefficient_control → Base → derivation_frame_existence.global_frame_existence_property → derivation_frame_existence.logarithmic_derivative_decomposition → variant_with_algebraic_independence → reduction_to_finite_valuation_sets → main_frame_existence_theorem
  eval_poly_ring_hom : polynomial_action_properties → derivation_frame_existence.ultraproduct_transfer_framework → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence → bivariate_eval_subalgebra
  finite_prime_ideal_witness : uniform_boundedness_principle
  holds_commutation_under_algebra_map : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → main_frame_existence_theorem → derivation_frame_existence.height_bound_algebraic_independent_specialization_derivation_frame_existence_3 → derivation_frame_existence.height_bound_properties_derivation_frame_existence → bivariate_eval_subalgebra → uniform_boundedness_principle → main_structure_unitary_approximation_setup
  int_to_zmod_map : diophantine_full_statement_extends_hypotheses → invariance_properties → fraction_ring_transfer → trivial_square_zero_spec → analytic_extension_property_ideal_saturation_main_theorems → analytic_family_derivative_compatibility → homogeneous_euler_vector_field → property_equivalence_existence

structure stability_axiom_structure : Prop where
  valuation_axiom_6 : valuation_axiom_system
  flat_implies_chain : diophantine_hypotheses → flat_implies_good_prime_chain
  good_prime_chain : diophantine_hypotheses → generated_ideal_good_prime_chain
  derive : derivation_extension_from_jacobian_ideal_saturation_main_theorems_2
  fromSpecStalk_generic_is_dominant : diophantine_hypotheses → prime_ideal_determined_by_derivations
  constant : diophantine_hypotheses → proportional_mod_ideal
  ratio : diophantine_hypotheses → valuation_axiom_system → proportional_mod_ideal → most_zeros_in_height_bound
  witness_basis : valuation_axiom_system → valuation_witness_basis_over_subring
  valuation_scalar_bound_3 : diophantine_hypotheses → valuation_axiom_system → derivation_extension_from_jacobian_ideal_saturation_main_theorems_2 → prime_ideal_determined_by_derivations → valuation_witness_basis_over_subring → valuation_scalar_bound
  sep : diophantine_hypotheses → valuation_axiom_system → flat_implies_good_prime_chain → most_zeros_in_height_bound → valuation_scalar_bound → separates_points_by_algebra_maps
  closure : field_extension_ideal_axioms → integral_span
  stable_form_prop : diophantine_full_statement_extends_hypotheses → flat_implies_good_prime_chain → integral_span → stable_form_properties
  unit_gl_preservation : diophantine_full_statement_extends_hypotheses → separates_points_by_algebra_maps → integral_span → stable_form_properties → stable_form_unit_gl_preservation
  upper_unipotent_element : polynomial_action_properties → nilpotent_matrix_annihilation
  normalized_weyl_element : polynomial_action_properties → hensel_lift_transcendence
  multiplicative_jordan_chevalley : polynomial_action_properties → matrix_conjugation_decomposition
  stab_u : diophantine_full_statement_extends_hypotheses → stable_form_properties → stable_form_unit_gl_preservation → nilpotent_matrix_annihilation → hensel_lift_transcendence → matrix_conjugation_decomposition → Stab
  span_ideal_saturation : diophantine_full_statement_extends_hypotheses → nonvanishing_det_condition → span_characterization_ideal_saturation_main_theorems
  stable_form_bound_2 : diophantine_full_statement_extends_hypotheses → Stab → span_characterization_ideal_saturation_main_theorems → stable_form_bound
  ideal_saturation : diophantine_full_statement_extends_hypotheses → Stab → ideal_decomposition_ideal_saturation_main_theorems
  h_gl_entry_bound : polynomial_action_properties → derivation_frame_existence.derivation_axioms → derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence → uniform_boundedness_principle → gl_entry_height_bound
  quotient_property : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → fraction_ring_transfer → generated_ideal_good_prime_chain → uniform_boundedness_principle → chain_and_tails_property
  growth_implies_bound : polynomial_action_properties → derivation_frame_existence.valuation_theoretic_facts → coefficient_height_control
  polynomial_bound_implies_main : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.dual_extension_main_theorem → derivation_frame_existence.bounded_degree_galois_closure → invariance_properties → stable_form_properties → stable_form_unit_gl_preservation → stable_form_bound →
    gl_entry_height_bound → chain_and_tails_property → coefficient_height_control → ∀ a b, 0 < a → valuation_stability_transfer a b → filtered_submodule_main_theorem a b
  global : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.field_structure_main_convergence → invariance_properties → stable_form_properties → stable_form_unit_gl_preservation → chain_and_tails_property → coefficient_height_control → global_stability_from_local
  explicit_height_bound_theorem : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.height_bound_properties_derivation_frame_existence → invariance_properties → ideal_decomposition_ideal_saturation_main_theorems → global_stability_from_local → ∀ a b, 0 < a → filtered_submodule_main_theorem a b → height_bound_theorem a b
  finite_set_covers_transformed_polynomials : ∀ a b, height_bound_theorem a b → computable_enumeration_number_fields a b

theorem axioms_imply_stability_hypothesis (f : derivation_frame_existence.main_axiom_structure) (l : diophantine_framework) : diophantine_hypotheses :=
  have pointwise_subset_of_family_eq := f.operational_identities
  have mv := l.gl_action_axioms_2 pointwise_subset_of_family_eq
  have relation_compose := l.gl_action_preserves_val pointwise_subset_of_family_eq l.saturation_axioms_2 mv
  have sum_is_type_fn := l.implies_derivation_frame pointwise_subset_of_family_eq l.graded_system_axioms_2 mv
  have lp := l.prime_ideal_existence l.construct_jacket_instance
  have addition_is_invariant := l.radical l.saturation_axioms_2 l.graded_system_axioms_2 l.field_ext_axioms lp
  have ge := l.unit_ratio_nonvanishing l.saturation_axioms_2 l.graded_system_axioms_2 l.field_ext_axioms l.cramer l.construct_jacket_instance
  have ci := l.ideal_char_result l.graded_system_axioms_2 l.cramer
  have nz := l.factorial_from_nonvanishing l.saturation_axioms_2 l.graded_system_axioms_2
  have group_span_via_action := l.solutions l.graded_system_axioms_2
  have m_theorem := l.reg l.graded_system_axioms_2 (l.free l.graded_system_axioms_2) (l.uniform_torsion_fixed_property_approximation_spec_factorization l.graded_system_axioms_2) l.linear_form_implies_saturation
  have product_at_index_definition := l.base_change_property l.saturation_axioms_2 l.graded_system_axioms_2 l.cramer addition_is_invariant ci nz group_span_via_action m_theorem (l.graded_implies_smooth l.graded_system_axioms_2 addition_is_invariant ge nz group_span_via_action m_theorem)
  ⟨pointwise_subset_of_family_eq, l.saturation_axioms_2, l.graded_system_axioms_2, l.field_ext_axioms, mv, relation_compose, sum_is_type_fn, lp, addition_is_invariant, nz,
    l.h_base_change_prop l.saturation_axioms_2 l.graded_system_axioms_2 l.field_ext_axioms addition_is_invariant group_span_via_action m_theorem product_at_index_definition,
    l.h_field_invariance pointwise_subset_of_family_eq l.saturation_axioms_2 l.graded_system_axioms_2 l.field_ext_axioms mv relation_compose sum_is_type_fn, l.prop_finite_descent l.saturation_axioms_2 l.graded_system_axioms_2 l.cramer ci,
    l.finite_descent_prop l.graded_system_axioms_2, l.dioph_approx_params l.saturation_axioms_2 l.graded_system_axioms_2 group_span_via_action m_theorem, l.ideal_char l.saturation_axioms_2 l.graded_system_axioms_2 ge⟩

theorem axioms_imply_main_context (f : derivation_frame_existence.main_axiom_structure) (l : diophantine_framework) (m : main_axiom_structure) : diophantine_full_statement_extends_hypotheses :=
  ⟨axioms_imply_stability_hypothesis f l, m.poly_action_props, m.d_operator_axioms_2, m.alt_map_axioms⟩

theorem main_result_derivation_frame_existence (f : derivation_frame_existence.main_axiom_structure) (x : derivation_frame_existence.auxiliary_prop_structure) (recursive_sequence_def : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound) (swap_flag : valuation_bound_with_derivations_derivation_frame_existence) (l : diophantine_framework)
    (m : main_axiom_structure) : main_frame_existence_theorem :=
  have k := axioms_imply_main_context f l m
  have el := m.nullstellensatz_exists k
  have predicate_pullback_morphism := m.extract_coefficient k
  have pointwise_eq_of_set_family := m.implies_unimodular_subst k.matrix_substitution_polynomial f.lift
  have sl := m.covering_slice k.matrix_substitution_polynomial
  have co := m.core k el f.derivation_axioms_2 f.E_element_sum_zero (m.positive f.gram_det_props predicate_pullback_morphism) (m.gl_invariance k (m.analytic_extension_4 f.flow) predicate_pullback_morphism)
    (m.derivation_coeff_bound k f.gram_det_props (m.analytic_extension_4 f.flow) predicate_pullback_morphism) (m.valuation_bound_main_statement_holds k f.gram_det_props (m.log_product_decomposition_log_height_infinite_place_bound f.flow predicate_pullback_morphism (m.differentiable_function_lipschitz_bound recursive_sequence_def)))
    x.derivation_stabilizing_submodule swap_flag
  m.transcendence_degree_valuation_existence_holds k f.derivation_axioms_2 sl (m.base k f.derivation_axioms_2 pointwise_eq_of_set_family sl) (f.global_frame (f.desc f.derivation_axioms_2)) x.log_deriv_decomp
    (m.variant_with_algebraic_independence_2 k el f.derivation_axioms_2 co) (m.consistent_selection_sum k el (m.valuation_gl_invariance k) pointwise_eq_of_set_family sl x.finite_cover_val_subring)

theorem construct_global_estimate_from_axioms (f : derivation_frame_existence.main_axiom_structure) (x : derivation_frame_existence.auxiliary_prop_structure) (recursive_sequence_def : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound) (swap_flag : valuation_bound_with_derivations_derivation_frame_existence) (l : diophantine_framework)
    (m : main_axiom_structure) : main_structure_unitary_approximation_setup :=
  have k := axioms_imply_main_context f l m
  m.holds_commutation_under_algebra_map k (m.nullstellensatz_exists k) (main_result_derivation_frame_existence f x recursive_sequence_def swap_flag l m) x.h_height_specialization f.height_bound_14
    (m.eval_poly_ring_hom k.matrix_substitution_polynomial f.lift_to_QD f.height_bound_14 f.height_bound_expression_valuation_height_bounds_5) m.finite_prime_ideal_witness

theorem construct_tangent_result_from_axioms (f : derivation_frame_existence.main_axiom_structure) (membership_predicate_from_set_family : prime_ideal_division_property) (l : diophantine_framework) (m : main_axiom_structure) : property_equivalence_existence :=
  have k := axioms_imply_main_context f l m
  m.int_to_zmod_map k (m.h_invariance_props k (m.valuation_gl_invariance k) (m.fraction_ring_transfer_2 k)) (m.fraction_ring_transfer_2 k) (m.tangent k (m.nonvanishing_det k)) (m.analytic_extension_4 f.flow)
    (m.extract_coefficient k) (l.homogeneous_euler_vector_field_2 k.gen k.radical (l.local_division k.gen k.prime_ideal_existence (l.divides l.construct_jacket_instance l.fin2_decompose) membership_predicate_from_set_family))

theorem derive_key_inequality {a b : ℕ} (hm : height_bounds_and_homogenization a b) (cl : property_equivalence_existence) (ge : main_structure_unitary_approximation_setup) : valuation_stability_transfer a b := by
  intro s N n d r
  obtain ⟨c, θ, membership_predicate_from_set_family, tor⟩ := hm N n d (index_data_structure s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 membership_predicate_from_set_family r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem main_composite_bound {a b : ℕ} (ha : 0 < a) (ge : valuation_stability_transfer a b) (f : derivation_frame_existence.main_axiom_structure) (l : diophantine_framework) (m : main_axiom_structure) (t : stability_axiom_structure) :
    computable_enumeration_number_fields a b ∧ height_bound_theorem a b :=
  have k := axioms_imply_main_context f l m
  have bounding_sequence := k.todiophantine_hypotheses
  have gl_integral_lift := m.h_invariance_props k (m.valuation_gl_invariance k) (m.fraction_ring_transfer_2 k)
  have mm := t.flat_implies_chain bounding_sequence
  have cl := t.closure k.field
  have fl := t.stable_form_prop k mm cl
  have sf := t.unit_gl_preservation k (t.sep bounding_sequence t.valuation_axiom_6 mm (t.ratio bounding_sequence t.valuation_axiom_6 (t.constant bounding_sequence))
    (t.valuation_scalar_bound_3 bounding_sequence t.valuation_axiom_6 t.derive (t.fromSpecStalk_generic_is_dominant bounding_sequence) (t.witness_basis t.valuation_axiom_6))) cl fl
  have st := t.stab_u k fl sf (t.upper_unipotent_element k.matrix_substitution_polynomial) (t.normalized_weyl_element k.matrix_substitution_polynomial) (t.multiplicative_jordan_chevalley k.matrix_substitution_polynomial)
  have ta := t.quotient_property k f.valuation_facts (m.fraction_ring_transfer_2 k) (t.good_prime_chain bounding_sequence) m.finite_prime_ideal_witness
  have sz := t.growth_implies_bound k.matrix_substitution_polynomial f.valuation_facts
  have upper_half_digit := t.polynomial_bound_implies_main k f.valuation_facts f.height_bound_14
    (f.reduce_to_single_pivot f.valuation_facts (f.dualBasis f.reduced) (f.traceDual f.valuation_facts) f.trace_bnd_implies_norm_bnd) f.h_bounded_degree_galois gl_integral_lift fl sf
    (t.stable_form_bound_2 k st (t.span_ideal_saturation k (m.nonvanishing_det k))) (t.h_gl_entry_bound k.matrix_substitution_polynomial f.derivation_axioms_2 f.height_bound_expression_valuation_height_bounds_5 m.finite_prime_ideal_witness) ta sz a b ha ge
  have h := t.explicit_height_bound_theorem k f.height_bound_14 gl_integral_lift (t.ideal_saturation k st) (t.global k f.valuation_facts f.height_bound_14 f.glue gl_integral_lift fl sf ta sz) a b ha upper_half_digit
  ⟨t.finite_set_covers_transformed_polynomials a b h, h⟩

theorem trace_embedding_properties {a b : ℕ} (ha : 0 < a) (hm : height_bounds_and_homogenization a b) (f : derivation_frame_existence.main_axiom_structure) (x : derivation_frame_existence.auxiliary_prop_structure) (recursive_sequence_def : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound)
    (swap_flag : valuation_bound_with_derivations_derivation_frame_existence) (membership_predicate_from_set_family : prime_ideal_division_property) (l : diophantine_framework) (m : main_axiom_structure) (t : stability_axiom_structure) :
    computable_enumeration_number_fields a b ∧ height_bound_theorem a b :=
  main_composite_bound ha (derive_key_inequality hm (construct_tangent_result_from_axioms f membership_predicate_from_set_family l m) (construct_global_estimate_from_axioms f x recursive_sequence_def swap_flag l m)) f l m t

end ideal_saturation_main_theorems
