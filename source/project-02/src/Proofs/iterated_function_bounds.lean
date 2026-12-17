module
public import Proofs.geometric_height_statements
public import Proofs.modular_form_wronskian_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties

structure structure_system_definition : Prop where
  valuation_subring_germ_regularity : valuation_subring_stalk_existence
  comap : valuation_rank_comap_statement
  base : number_field_valuation_subring_maps
  valuation_subring_4 : double_step_derivation_height_main_2
  nonvanishing_val_bounds : generating_tuple_nonvanishing_and_valuation_bounds
  generators : ideal_sheaf_finite_support_statement
  height_bound_implies_opaque_proposition : implication_single_b
  gaussian_space : transcendence_degree_wronskian_bounds
  approx_val_monotone : lift_preserves_property_alt
  diophantine_bound_diagonal_specialization : schwarz_lemma_height_bounds
  growth_log_bound_props : lift_implies_pair_of_implications
  grid_pairs : implication_a_e_to_f_prop

theorem iterated_map_reaches_target (k : derivation_valuation_main.verification_structure_A) (l : derivation_valuation_main.valuation_subring_axioms) (p : structure_system_definition) {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G)
    (f_is_additive : lift_chain_structure G has_nat_size.entropy_admissibility) : lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] pair_valuation_inequality_statement := by
  replace f_is_additive : lift_chain_structure G^[99 ^ 0] has_nat_size.entropy_admissibility := f_is_additive
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have p_is_nonunit := l.pole (l.finite k.pole l.place)
  have ce := h₀.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => k.root _ _ h (f_is_additive.at h₀ 0)
  have sigma_fst_is_nat_fn := h₀.lift_induction_step 0 fun _ h => k.minpoly _ _ h (f_is_additive.at h₀ 0)
  have fa := h₀.lift_induction_step 1 fun _ h => k.factor _ _ h (f_is_additive.at h₀ 1) (first_coord_increases.at h₀ 1)
  have al := h₀.lift_induction_step 1 fun _ h => l.integral_over_F_implies_algebraic_over_O p_is_nonunit _ _ h (f_is_additive.at h₀ 1) (ce.at h₀ 1) (sigma_fst_is_nat_fn.at h₀ 1)
  have pointwise_sum_lift := h₀.lift_induction_step 2 fun _ h => l.simple _ _ h (f_is_additive.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have deg_lex_monomial_order := h₁.lift_base_case fun _ h => l.model _ _ h ((f_is_additive.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((pointwise_sum_lift.next h₀).at h₁ 0)
  have index_map_fin2_to_fin7 := h₁.lift_base_case fun _ h => k.integral_over_F_implies_algebraic_over_O _ _ h ((f_is_additive.next h₀).at h₁ 0) ((first_coord_increases.next h₀).at h₁ 0)
    ((sigma_fst_is_nat_fn.next h₀).at h₁ 0)
  exact h₂.lift_induction_step 0 fun _ h => p.gaussian_space k.dual k.ext (p.valuation_subring_4 k.pole l.place p.comap) _ _ h
    (((f_is_additive.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (index_map_fin2_to_fin7.at h₂ 0) (deg_lex_monomial_order.at h₂ 0)

theorem iterated_function_convergence (k : verification_structure_A) (s : polynomial_conditions_structure) (p : structure_system_definition) {H : ℕ → ℕ} (h₁ : good_function_structure_probabilistic_independence_bounds H) (drop_prefix_x : lift_chain_structure H^[99 ^ 0] strong_growth_condition)
    (fr : lift_chain_structure H^[99 ^ 1] pair_valuation_inequality_statement) :
    height_inequality_with_multiplicative_error (iterated_99_composition H) ∧ (lift_chain_structure H^[99 ^ 0] weighted_family.pair_height_bound_height_bounds_transfer → height_inequality_with_specific_error (iterated_99_composition H)) := by
  have f_is_additive : ∀ i, has_nat_size.entropy_admissibility H^[99 ^ i] := fun i => (drop_prefix_x.at h₁ i (Nat.zero_le i)).monomial_instance.1
  have ce := h₁.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have witt_vector_iterated_verschiebung := h₁.lift_induction_step 0 fun _ h => k.transfer _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.1
  have hs := h₁.lift_induction_step 0 fun _ h =>
    k.sections _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.2.1 (drop_prefix_x.at h₁ 0).sum_of_heights_height_bounds_special_sets
  have gp := h₁.lift_induction_step 0 fun _ h => s.genericPoint _ _ h (f_is_additive 0)
  have pt := h₁.lift_induction_step 1 fun _ h => s.nonarch_root_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (witt_vector_iterated_verschiebung.at h₁ 1)
  have mono_product_construction := h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).2 (drop_prefix_x.at h₁ 1).height_upper_bound_holds
  have pa := h₁.lift_induction_step 2 fun _ h => p.approx_val_monotone s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have twisted_action_on_triple := h₁.lift_induction_step 2 fun _ h => s.alg_indep_degree_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (pt.at h₁ 2)
  have hb := h₁.lift_induction_step 2 fun _ h => s.valuation_approx_bounds_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have span_2 := h₁.lift_induction_step 2 fun _ h => s.bounded_dep_monotonicity s.nonempty_extension_existence_valuation_ideal_multiplicative_properties s.centre _ _ h (f_is_additive 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.diophantine_bound_diagonal_specialization s.nonempty_extension_existence_valuation_ideal_multiplicative_properties (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.adjoin_closure s.valuation_subring_construction_2 (s.matrix_derivations s.bounded_rational_finite_set) k.wedge)
    (p.nonvanishing_val_bounds p.valuation_subring_germ_regularity s.rank k.evaluation p.base) _ _ (h₁.lift_from_iterate_dominates 3 (h₁.pow_99_iterate_bounded_by_f_omega (by norm_num)))
    (f_is_additive 3) (gp.at h₁ 3) (span_2.at h₁ 3) (pa.at h₁ 3) (twisted_action_on_triple.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (mono_product_construction.at h₁ 3), fun invariant_2 => top.1 ?_⟩
  exact (h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).1 (invariant_2.at h₁ 1)).at h₁ 3

theorem final_composite_result (k : verification_structure_A) (k' : derivation_valuation_main.verification_structure_A) (l : derivation_valuation_main.valuation_subring_axioms) (s : polynomial_conditions_structure) (p : structure_system_definition) (w : def_convergent_sequence_a)
    (e : def_convergent_sequence_b) : equal_sums_powers_main := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, good_function_structure_probabilistic_independence_bounds G → lift_chain_structure G P → lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.G_le_f_omega b).trans (h₀.iterated_99_composition.G_le_f_omega b)).trans (h' b)
  have a := iterated_function_convergence k s p w.1.iterated_99_composition.iterated_99_composition (up w.1 w.2.2) (iterated_map_reaches_target k' l p w.1 fun _ h => (w.2.2 _ h).monomial_instance.1)
  have b := iterated_function_convergence k s p e.1.iterated_99_composition.iterated_99_composition (up e.1 fun _ h => (e.2.2 _ h).weak)
    (iterated_map_reaches_target k' l p e.1 fun _ h => (e.2.2 _ h).weak.monomial_instance.1)
  unfold equal_sums_powers_main iterated_triple_composition_b iterated_triple_composition_a
  rw [three, three]
  exact ⟨⟨k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).height_upper_bound_holds)⟩,
    k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ w.2.1)), a.1⟩

theorem triple_property_conclusion (k : verification_structure_A) (s : polynomial_conditions_structure) (p : structure_system_definition) (h₀ : distance_completeness.equal_sums_powers_main) (h : equal_sums_powers_main) :
    manin_height_bound_main_geometric_height_bound_statements_2 ∧ manin_mumford_condition_with_log_discriminant_geometric_height_bound_statements_2 ∧ manin_mumford_condition_bounded_degree_geometric_height_bound_statements_2 := by
  have atlas := s.atlas k.algebraic_dependence_witness_valuation_set_transcendental_membership s.psi_eval_dense_set_cover_map s.bounded_rational_finite_set (s.matrix_derivations s.bounded_rational_finite_set)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.adjoin_element_norm_bound_valuation_wronskian_derivation_main_3 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties
  have of := p.growth_log_bound_props s.nonempty_extension_existence_valuation_ideal_multiplicative_properties atlas
    (s.trans_basis_degree (s.trace_multiplicative_bound s.adic_val_bound s.alg_indep_inversion_adjoin_2) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.height_bound_implies_opaque_proposition s.nonempty_extension_existence_valuation_ideal_multiplicative_properties poly s.germ_to_function_field) s.generic_point_regularity p.generators
    (p.height_bound_implies_opaque_proposition s.nonempty_extension_existence_valuation_ideal_multiplicative_properties poly s.germ_to_function_field) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.grid_pairs s.nonempty_extension_existence_valuation_ideal_multiplicative_properties s.psi_eval_dense_set_cover_map ((of _).1 h.1.2)⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
