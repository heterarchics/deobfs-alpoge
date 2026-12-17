module
public import Proofs.lift_induction_assembly
public import Proofs.minpoly_height_transfer

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_framework_2
open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.Field bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain recursive_height_bound_chain transcendence_height_bounds modular_forms_eisenstein_galois proof_dependency_graph weighted_family
variable {G : ℕ → ℕ}

def boundary_divisor_structure (G : ℕ → ℕ) : Prop := size_bound_class.entropy_admissibility G ∧ size_bound_class.cramer_rule_determinant G ∧ height_bound_from_witness G ∧ unique_witness_height_bound G ∧ field_diophantine_bound G ∧
  field_derivative_bound G ∧ field_integral_bound G ∧ field_nonvanishing_polynomial G ∧ field_height_bound_field_extension_transfer G ∧ auxiliary_nonvanishing_statement G

def property_transfer_statement : Prop := ∀ G G', level_relation 4 G G' → uniform_bound_existence_height_and_lattice_definitions G → boundary_divisor_structure G'

def modular_action_structure (G : ℕ → ℕ) : Prop := boundary_divisor_structure G ∧ dual_uniqueness_and_galois G ∧ height_bound_inductive_step_height_bound_descent_and_lift G ∧ height_bound_descent G ∧ derivation_extension_and_span_characterization G ∧
  valuation_optimality_and_invariance G ∧ derivation_decomposition_with_bracket_conditions G ∧ valuation_bound_across_morphism G ∧ bracket_height_bound G ∧ main_alternative G ∧
  germ_existence_condition G ∧ main_assembly_and_implication_chain G ∧ auxiliary_transfer_statement G ∧ integral_dependence_transfer G ∧ number_field_valuation_bound_approximation_derivation_extension G ∧ factorial_height_estimate G

def pairwise_property (G : ℕ → ℕ) : Prop := height_bound_multivariable G G ∧ height_bound_simplex G G ∧ height_bound_pair_height_bound_framework_3 G G

structure verification_structure_A : Prop where
  dual : dual_exists
  pm_map_sigma_mul_G_identity : derivation_logarithmic_matrix.existence_dual_derivations
  ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3
  expansion : adelic_transcendence_setup.finite_places_bijection.derivation_span_by_transcendence_basis
  deriv_compat : adelic_transcendence_setup.finite_places_bijection.derivation_compatibility_under_embedding_ultrafilter_height_main_assembly
  dirichlet_theorem : adelic_transcendence_setup.finite_places_bijection.finite_places_bijection_primes
  option_eval_helper : adelic_transcendence_setup.modular_forms_eisenstein_galois.product_formula_axiom
  bracket : adelic_transcendence_setup.commutator_log_deriv_identity
  rho_def : adelic_transcendence_setup.lie_algebra_decomposition_property_adelic_transcendence_setup
  short : adelic_transcendence_setup.simultaneous_approximation_property_adelic_transcendence_setup
  wronskian : adelic_transcendence_setup.proof_dependency_graph.jacobian_nonsingular
  simple : main_implication_framework.alg_hom_smoothness
  reduced_matrix_construction : main_implication_framework.polynomial_coefficient_valuation_bound
  of_target : main_implication_framework.critical_point_valuation_existence_derivation_valuation_extension_2
  closure : main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2
  above : adelic_transcendence_setup.weighted_family.finite_place_evaluation
  rankOne : adelic_transcendence_setup.weighted_family.nonarchimedean_bounds
  compare : height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence
  le : height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2
  sum : affine_cover_data_matrix_quadratic_forms.product_absolute_values
  count : affine_cover_data_matrix_quadratic_forms.bad_place_height_formula
  etale : jacobian_determinant_nonvanishing
  tangent : field_jacobian_criterion

structure verification_structure_B : Prop where
  mono : bound_transfer_lemma
  values : dual_chain_to_uniqueness_galois
  lift : extension_field_existence
  cut : partial_derivative_substitution
  fin2_decompose : lift_preserves_height_bound_height_bound_descent_and_lift
  next : derivative_implies_descent_height_bound_descent_and_lift_2
  kernel : single_point_extension
  relative : polynomial_coefficient_bounds_2
  push : lift_preserves_triple_property
  main_result_height_bound_roth_theorem_6 : lift_preserves_property_a_approximation_derivation_extension
  root : finite_set_domain_bound_valuation
  minpoly : lift_preserves_property_c_approximation_derivation_extension
  instance_construction_discriminant_height_main : lift_preserves_property_d_approximation_derivation_extension
  factor : lift_preserves_property_e_approximation_derivation_extension
  simple : lift_preserves_property_f_approximation_derivation_extension
  extend : lift_preserves_property_g_approximation_derivation_extension
  transfer : lift_preserves_property_h_approximation_derivation_extension
  uniform_valuation_bound_valuation_bound_construction : multivariate_valuation_optimization
  integral_operator : lift_preserves_property_i_approximation_derivation_extension
  expansion : lift_preserves_property_j_approximation_derivation_extension
  pivot : lift_implies_matrix_decomposition_property
  opaque_real_bound_chain : lift_implies_determinant_bounds
  approx_main_derivation : product_formula_implies_finite_support_log_bound
  aux_monotonicity : lift_preserves_derivation_span_characterization
  prop_lift_pres_b : prop_lift_preservation_b
  defect_at_b : prop_lift_preservation_c
  rho_def : prop_lift_preservation_d
  modified_energy_functional : weight_valuation_wronskian
  level : finite_set_extension_to_large_set
  dichotomy : prop_lift_preservation_f
  commuting : lift_preserves_property_derivation_lift_properties
  wronskian : jacobian_nonsingular_implies_nonvanishing_minor_derivation_lift_properties
  feasible_set_def : level_one_lift_preserves
  lift_preserves_deriv_2 : lift_preserves_derivation_lift_properties_2
  degree : lift_preserves_derivation_lift_properties_3
  symm_implies : implication_transfer_to_number_field
  lift_preserves_deriv : lift_preserves_derivation_lift_properties_5
  zero_and_unit_vectors : auxiliary_condition_implication
  leading : derivation_product_expansion_identity_derivation_lift_properties
  order : lift_preserves_derivation_lift_properties_7
  recursive_finset : wronskian_dependence_condition_proposition
  pm_map_sigma_mul_G_identity : lift_preserves_property_a_derivation_lift_properties
  split : lift_preserves_property_b_derivation_lift_properties_2
  gate : lift_preserves_property_c_derivation_lift_properties
  quotient : lift_preserves_property_d_derivation_lift_properties_2
  space : valuation_weight_and_derivation_bounds
  is_scalar_tower_map : lift_implies_transfer
  valuation_tools : lift_implies_derivation_bound
  sum : lift_implies_property_a_height_bounds_transfer

structure verification_structure_C : Prop where
  level : combined_height_bound_property
  adjoin : iteration_implies_main_result
  lie_algebra_derivation : derivation_lie_algebra
  height : prop_implication_c_nullstellensatz_lift_framework
  mono : prop_universal_implication
  step : prop_complex_lift_statement
  defect_at_b : inductive_step_bound_height_bound_framework_3
  free : degree_bound_step
  iterate_lift_bounded : auxiliary_homotopy_bounds
  pole : lift_implies_matrix_nonvanishing
  is_scalar_tower_map : size_depth_complexity_upper_bounds
  base : exists_good_structure
  minpoly : minpoly_coeff_height_bound_height_bounds_transfer
  mono_degree_tower_prop : lift_quadruple_property_transfer
  frames : lift_implies_binary_property
  quot : lift_implies_property_b_height_bounds_transfer_3
  pseudo_rank_sum : lift_implies_binary_property_b_height_bounds_transfer_2
  field : lift_implies_property_c_height_bounds_transfer
  lift_height_transfer : lift_implies_property_d_height_bounds_transfer
  dominance_via_pointwise_bounds : property_implies_binary_relation_height_bounds_transfer_2

theorem iterated_property_transfer (k : verification_structure_A) (s : verification_structure_B) (h₀ : good_basis_data G) (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties : lift_chain_structure G^[99 ^ 0] boundary_divisor_structure) :
    lift_chain_structure (iterated_99_composition^[4] G) modular_action_structure := by
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have h₃ := h₂.iterated_99_composition
  have coeff_map_sum := s.approx_main_derivation k.option_eval_helper
  have wr := s.wronskian k.wronskian
  have va := h₀.lift_induction_step 0 fun _ h => s.values _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.1
  have ch := h₀.lift_induction_step 0 fun _ h => s.fin2_decompose k.dual s.lift k.etale _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have iterate_99 := h₀.lift_induction_step 0 fun _ h => s.next s.cut _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.1
  have ke := h₀.lift_induction_step 0 fun _ h => s.kernel _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.1
  have scaled_lambda := h₀.lift_induction_step 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.lift_induction_step 2 fun _ h => s.push k.pm_map_sigma_mul_G_identity k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 2).1 (va.at h₀ 2) (scaled_lambda.at h₀ 2)
  have ce := h₀.lift_induction_step 0 fun _ h => s.main_result_height_bound_roth_theorem_6 _ _ h
  have hermitian_ratio := h₀.lift_induction_step 0 fun _ h => s.root _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have mp := h₀.lift_induction_step 0 fun _ h => s.minpoly _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have fa := h₀.lift_induction_step 1 fun _ h => s.factor _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (hermitian_ratio.at h₀ 1)
  have pointwise_eq_of_set_family := h₀.lift_induction_step 2 fun _ h => s.simple k.pm_map_sigma_mul_G_identity _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 2).1 (ce.at h₀ 2) (hermitian_ratio.at h₀ 2) (fa.at h₀ 2)
  have witt_vector_iterated_verschiebung := h₀.lift_induction_step 0 fun _ h => s.transfer _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.2.2.2.2.1
  have option_elim_selector := h₀.lift_induction_step 0 fun _ h => s.pivot _ _ h
  have full_witness_property := h₀.lift_induction_step 1 fun _ h => s.opaque_real_bound_chain _ _ h (option_elim_selector.at h₀ 1)
  have de := h₀.lift_induction_step 0 fun _ h => s.aux_monotonicity k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.1
  have algebraic_dependence_scaling_algebraic_dependence_bounds := h₀.lift_induction_step 1 fun _ h => s.prop_lift_pres_b k.option_eval_helper k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have perm_cond_apply := h₀.lift_induction_step 2 fun _ h =>
    s.defect_at_b k.expansion k.ext coeff_map_sum _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 2).1 (de.at h₀ 2) (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 2) (full_witness_property.at h₀ 2).2.2
  have cs := h₀.lift_induction_step 1 fun _ h => s.rho_def k.expansion k.bracket k.rho_def _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.lift_induction_step 2 fun _ h => s.modified_energy_functional k.option_eval_helper coeff_map_sum k.bracket _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 2) (full_witness_property.at h₀ 2).1 (full_witness_property.at h₀ 2).2.1
  have inverse_determinant_scalar := h₀.lift_induction_step 2 fun _ h => s.dichotomy k.option_eval_helper k.short _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 2).1 (de.at h₀ 2) (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 2)
  have tuple_x := h₀.lift_induction_step 1 fun _ h => s.commuting k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.lift_induction_step 1 fun _ h => s.degree _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (de.at h₀ 1)
  have d_tau_bound_inequality := h₀.lift_induction_step 2 fun _ h => s.symm_implies _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have family_restrict_to_inl := h₀.lift_induction_step 2 fun _ h => s.lift_preserves_deriv k.option_eval_helper coeff_map_sum _ _ h (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 2)
  have fd := h₀.lift_induction_step 0 fun _ h => s.pm_map_sigma_mul_G_identity k.pm_map_sigma_mul_G_identity k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have sd := h₀.lift_induction_step 0 fun _ h => s.split k.expansion _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have sg := h₀.lift_induction_step 3 fun _ h => s.gate s.mono k.dual k.deriv_compat k.dirichlet_theorem _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 3).2.2.2.2.1
  have delta_commutes_with_frac_ring_poly_relation_properties_3 := h₀.lift_induction_step 1 fun _ h => s.is_scalar_tower_map k.dual k.ext s.lift _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 1).1 (hermitian_ratio.at h₀ 1)
  have cf := h₀.lift_induction_step 0 fun _ h =>
    s.valuation_tools k.dual k.ext k.compare _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).2.2.2.2.2.1
  have pointwise_subset_of_family_eq := h₀.lift_induction_step 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have a_anticommutes_with_b := h₁.lift_base_case fun _ h => s.instance_construction_discriminant_height_main k.simple k.reduced_matrix_construction k.of_target _ _ h ((polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.next h₀).at h₁ 0).1
    ((hermitian_ratio.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.lift_base_case fun _ h => s.feasible_set_def _ _ h (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h₀ 0).1
  have i₁ := polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.next h₀
  have io := h₁.lift_induction_step 0 fun _ h => s.lift_preserves_deriv_2 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have poly_grade := h₁.lift_induction_step 0 fun _ h => s.zero_and_unit_vectors k.option_eval_helper s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((algebraic_dependence_scaling_algebraic_dependence_bounds.next h₀).at h₁ 0) (wo.at h₁ 0)
  have tau_f_in_valuation_ring := h₁.lift_induction_step 1 fun _ h => s.order k.option_eval_helper s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((algebraic_dependence_scaling_algebraic_dependence_bounds.next h₀).at h₁ 1) (wo.at h₁ 1) (poly_grade.at h₁ 1)
  have two : ∀ {P i}, lift_chain_structure G^[99 ^ i] P → i ≤ 99 → lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, lift_chain_structure G^[99 ^ i] P → i ≤ 99 → lift_chain_structure (iterated_99_composition (iterated_99_composition (iterated_99_composition G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.lift_base_case fun _ h => s.recursive_finset wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two algebraic_dependence_scaling_algebraic_dependence_bounds (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two tuple_x (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two d_tau_bound_inequality (by norm_num)).at h₂ 0) ((two family_restrict_to_inl (by norm_num)).at h₂ 0) ((tau_f_in_valuation_ring.next h₁).at h₂ 0)
  have ex := h₂.lift_base_case fun _ h => s.extend _ _ h (a_anticommutes_with_b.at h₂ 0) ((two pointwise_eq_of_set_family (by norm_num)).at h₂ 0)
  have le := h₂.lift_induction_step 0 fun _ h => s.expansion k.ext k.closure s.uniform_valuation_bound_valuation_bound_construction _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (a_anticommutes_with_b.at h₂ 0) ((two witt_vector_iterated_verschiebung (by norm_num)).at h₂ 0)
  have lp := h₃.lift_induction_step 0 fun _ h => s.integral_operator k.pm_map_sigma_mul_G_identity k.ext k.closure s.uniform_valuation_bound_valuation_bound_construction _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three witt_vector_iterated_verschiebung (by norm_num)).at h₃ 0)
  have lq := h₃.lift_induction_step 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three algebraic_dependence_scaling_algebraic_dependence_bounds (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have val_le_sup := h₃.lift_induction_step 2 fun _ h => s.space s.mono k.option_eval_helper _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three algebraic_dependence_scaling_algebraic_dependence_bounds (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, lift_chain_structure G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties (by norm_num), four va (by norm_num), four ch (by norm_num), four iterate_99 (by norm_num),
    four de (by norm_num), four algebraic_dependence_scaling_algebraic_dependence_bounds (by norm_num), four cs (by norm_num), four perm_cond_apply (by norm_num), four cg (by norm_num),
    four inverse_determinant_scalar (by norm_num), (al.next h₃) _ hG, (val_le_sup.next h₃) _ hG, four delta_commutes_with_frac_ring_poly_relation_properties_3 (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four pointwise_subset_of_family_eq (by norm_num)⟩

theorem final_transfer_result (t : verification_structure_C) (h : good_basis_data G) (loc : lift_chain_structure G modular_action_structure) : rational_point_bound_property (iterated_99_composition G) (iterated_99_composition^[3] G)^[99 ^ 0] :=
  have l := loc _ h.G_le_f_omega
  t.adjoin _ (iterated_99_composition^[2] G) _ ⟨h.iterate_f_omega_is_fast_growing 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.iterated_99_composition, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem iterated_bound_growth_height_bound_framework_3 (h : good_basis_data G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (iterated_99_composition^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    lift_chain G (iterated_99_composition G) (iterated_99_composition^[3] G)^[99 ^ i] G' :=
  ⟨level_relation.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.tower_iterate_ack_bound 1 2 b).trans ((h.iterate_f_omega_is_fast_growing 3).power_bound_U_sixty (Nat.zero_le i) b), (h.iterate_f_omega_is_fast_growing 3).lift_from_iterate_dominates i hG⟩

theorem local_to_free_property (k : verification_structure_A) (s : verification_structure_B) (t : verification_structure_C) (h : good_basis_data G) (loc : lift_chain_structure G modular_action_structure) :
    lift_chain_structure (iterate_lift_bounded G) fun G' => bounded_degree_inequality G' fun _ => True := by
  have step : ∀ {G}, good_basis_data G → lift_chain_structure G modular_action_structure → descent_property_height_bound_framework_3 G (iterated_99_composition^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, algebraic_dependence_scaling_algebraic_dependence_bounds, cs, perm_cond_apply, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.lie_algebra_derivation k.expansion k.ext) (t.height k.option_eval_helper) s.level _ _ _ _ (iterated_bound_growth_height_bound_framework_3 h 0 fun _ => le_rfl)
      la he va de algebraic_dependence_scaling_algebraic_dependence_bounds cs perm_cond_apply cg (final_transfer_result t h loc)
  have top : ∀ n b, (iterated_99_composition^[3] (iterated_99_composition^[4 * n] G))^[99 ^ (1 + 1)] b ≤ iterated_99_composition^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.iterate_f_omega_is_fast_growing _).iterate_f_omega_is_fast_growing 3).pow_99_iterate_bounded_by_f_omega (by norm_num) b
  have up : ∀ n, lift_chain_structure (iterated_99_composition^[4 * n] G) modular_action_structure := fun n _ hG => loc _ fun b => by
    have := h.tower_iterate_ack_bound 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, bounded_derivations_inequality (iterated_99_composition^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, perm_cond_apply, -, inverse_determinant_scalar, al, val_le_sup, -⟩ := up n _ fun _ => le_rfl
      exact t.defect_at_b s.mono n _ _ _ _ (iterated_bound_growth_height_bound_framework_3 (h.iterate_f_omega_is_fast_growing _) 1 (top n)) va inverse_determinant_scalar (t.mono _ perm_cond_apply) al val_le_sup
        (step (h.iterate_f_omega_is_fast_growing _) (up n)) ih
  refine (t.iterate_lift_bounded s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, inverse_determinant_scalar, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (iterated_bound_growth_height_bound_framework_3 (h.iterate_f_omega_is_fast_growing _) 1 (top n)) va inverse_determinant_scalar (step (h.iterate_f_omega_is_fast_growing _) (up n)) (below n)

theorem local_property_base_case {P : (ℕ → ℕ) → Prop} (h : lift_chain_structure G P) : lift_chain_structure G^[99 ^ 0] P := h

theorem local_property_iterate {P : (ℕ → ℕ) → Prop} (hG : good_basis_data G) (h : lift_chain_structure G P) (n : ℕ) : lift_chain_structure (iterated_99_composition^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.tower_iterate_ack_bound 0 n b :).trans (h' b)

theorem free_implies_next_level (k : verification_structure_A) (s : verification_structure_B) (t : verification_structure_C) (h : good_basis_data G) (loc : lift_chain_structure G modular_action_structure)
    (free : bounded_degree_inequality G fun _ => True) : hydra_growth_complexity_bounds (iterated_99_composition^[3 + 1] G) := by
  have h₃ := h.iterate_f_omega_is_fast_growing 3
  have pole : padic_matrix_existence (iterated_99_composition^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.option_eval_helper s.level _ _ _ _ (iterated_bound_growth_height_bound_framework_3 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (final_transfer_result t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, pointwise_subset_of_family_eq⟩ := (local_property_base_case (local_property_iterate h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.is_scalar_tower_map s.mono _ _ (h₃.lift_from_iterate_dominates (0 + 1) (h₃.pow_99_iterate_bounded_by_f_omega (by norm_num))) la va cf le pole pointwise_subset_of_family_eq

theorem implies_height_bound_framework_3_2 (k : verification_structure_A) (s : verification_structure_B) (t : verification_structure_C) (h : good_basis_data G) (loc : lift_chain_structure G modular_action_structure)
    (is_scalar_tower_map : hydra_growth_complexity_bounds G) : valuation_conductor_and_jacobian (iterated_99_composition^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, delta_commutes_with_frac_ring_poly_relation_properties_3, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.mono_degree_tower_prop s.mono t.base t.minpoly k.tangent _ _ _ _ (iterated_bound_growth_height_bound_framework_3 h 0 ((h.iterate_f_omega_is_fast_growing 3).pow_99_iterate_bounded_by_f_omega (by norm_num)))
    la ta delta_commutes_with_frac_ring_poly_relation_properties_3 is_scalar_tower_map (final_transfer_result t h loc)

theorem main_composite_bound (k : verification_structure_A) (t : verification_structure_C) (h : good_basis_data G) (loc : lift_chain_structure G modular_action_structure) (fin_function_fin_equiv_combinatorics : valuation_conductor_and_jacobian G) :
    pairwise_property (iterated_99_composition G) := by
  have polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties : lift_chain_structure G^[99 ^ 0] boundary_divisor_structure := fun _ h' => (loc _ h').1
  have fr := h.lift_induction_step 0 fun _ h' => t.frames k.le _ _ h' (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 0).2.2.1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 0).2.2.2.1 fin_function_fin_equiv_combinatorics
  have neg_j_times_tau := h.lift_induction_step 1 fun _ h' => t.quot _ _ h' (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 1).2.2.1 (fr.at h 1)
  have tm := h.lift_induction_step 2 fun _ h' => t.pseudo_rank_sum _ _ h' (neg_j_times_tau.at h 2)
  have d_dx2 := h.lift_induction_step 1 fun _ h' => t.field _ _ h' (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 1).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have vandermonde_determinant_product := h.lift_induction_step 2 fun _ h' => t.lift_height_transfer k.sum k.count _ _ h' (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 2).1 (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 2).2.2.2.2.2.2.2.1
    (polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties.at h 2).2.2.2.2.2.2.2.2.2 (d_dx2.at h 2)
  exact ⟨fr _ (h.pow_99_iterate_bounded_by_f_omega (by norm_num)), tm _ (h.pow_99_iterate_bounded_by_f_omega (by norm_num)),
    t.dominance_via_pointwise_bounds k.dual k.ext _ (vandermonde_determinant_product _ (h.pow_99_iterate_bounded_by_f_omega (by norm_num)))⟩

theorem bounding_pair_gives (k : verification_structure_A) (s : verification_structure_B) (t : verification_structure_C) (base : tower_bound_monotonicity) (boundary_divisor_structure_holds : property_transfer_statement)
    {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} (bound_with_fin_indices : finite_type_bound_property B) (pass : oracle_property combined_degree_bound_bounded_height_framework) : pairwise_property (composed_iterate_bound B combined_degree_bound_bounded_height_framework) := by
  obtain ⟨h₀, hc⟩ := base B combined_degree_bound_bounded_height_framework bound_with_fin_indices pass
  have quadratic_distance_inequality_spec : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [composed_iterate_bound, quadratic_distance_inequality_spec, nine]
  generalize tower_base_function B combined_degree_bound_bounded_height_framework = G at h₀ hc
  have polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties : lift_chain_structure (iterated_99_composition^[4] G) boundary_divisor_structure := fun _ h => boundary_divisor_structure_holds _ _ ⟨h₀, h⟩ hc
  have loc := iterated_property_transfer k s (h₀.iterate_f_omega_is_fast_growing 4) (local_property_base_case polynomial_prop_bundle_instance_poly_main_theorems_and_height_properties)
  have h₈ := (h₀.iterate_f_omega_is_fast_growing 4).iterate_f_omega_is_fast_growing 4
  obtain ⟨hC, hle, -⟩ := t.iterate_lift_bounded s.mono _ h₈
  have free := local_to_free_property k s t h₈ loc _ fun _ => le_rfl
  replace loc : lift_chain_structure (iterate_lift_bounded (iterated_99_composition^[4] (iterated_99_composition^[4] G))) modular_action_structure := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact main_composite_bound k t ((hC.iterate_f_omega_is_fast_growing _).iterate_f_omega_is_fast_growing _) (local_property_iterate (hC.iterate_f_omega_is_fast_growing _) (local_property_iterate hC loc _) _)
    (implies_height_bound_framework_3_2 k s t (hC.iterate_f_omega_is_fast_growing _) (local_property_iterate hC loc _) (free_implies_next_level k s t hC loc free))

end bounded_height_framework_2.V.height_bound_framework_2
