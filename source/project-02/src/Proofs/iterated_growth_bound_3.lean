module
public import Proofs.valuation_height_framework
public import Proofs.iterated_function_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness

structure cone_hypotheses : Prop where
  integral_over_F_implies_algebraic_over_O : main_implication_framework.algebraic_element_valuation_transfer
  closure : main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2
  dual : dual_derivations_exist_diophantine_approximation_framework_2
  monic : Field.polynomial_ball_containment
  count : chart_data_matrix_quadratic_forms.bad_place_height_formula
  trdeg : property_v_rational_descent
  basis : property_v_derivations_basis_kahler_differential_scheme_theory_2
  evaluation : property_v_evaluation_determinant

structure valuation_subring_axioms : Prop where
  sizes : approximation_condition_weighted_triple_approximation
  mv_poly_coeff_bounds : valuation_polynomial_factorization_lift_preservation_main_theorems
  fraction : integral_criterion_valuation
  index_indicator : l_function_analytic
  descend : ramification_height
  rational_scaling : rational_scaling_and_valuation
  distinguished_elements_valuation_2 : distinguished_elements_valuation
  conductor : integral_closure_via_monic_poly
  quotient_formally_unramified_five_adic_dvr_construction : discriminant_prime_bound
  poly_derivations : option_polynomial_derivations
  wronskian_indep : jacobian_factorization_lift_preservation_main_theorems
  shift_y : bounded_dependence_growth
  generator : intermediate_field_evaluation
  val_subring_closure : main_lift_implication
  upper_range_set_is_closed : final_lift_implication
  resultant_integrality_valuation : prop_chain_with_one_hypothesis
  shadow : valuation_basic_properties
  round : valuation_monomial_integrality
  iterate_preserves : trivial_unit_group_transfer
  h_lift_preserves_height : implication_from_and
  valuation_aeval_scaling_2 : conditional_transfer_to_prime
  lifted_polynomial : lift_preserves_field_property_height_bound_valuation_framework_3
  pair_height_bounds_3 : pair_height_bounds
  finsupp_height_abc_2 : finsupp_height_abc
  dominance_via_pointwise_bounds : error_bound_with_log_factor
  lang : lift_preserves_counting_bounds_height_bound_counting_lift_3
  opaque_namespace_property_instance : derivation_wronskian_height

theorem iterated_growth_bound_step (k : distance_completeness.verification_structure_A) (s : polynomial_conditions_structure) (a : cone_hypotheses) (p : valuation_subring_axioms) {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G)
    (drop_prefix_x : lift_chain_structure G strong_growth_condition) : lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 0] fun H => local_unit_adjustment H fun _ => True := by
  replace drop_prefix_x : lift_chain_structure G^[99 ^ 0] strong_growth_condition := drop_prefix_x
  have f_is_additive : ∀ i, has_nat_size.entropy_admissibility G^[99 ^ i] := fun i => (drop_prefix_x.at h₀ i (Nat.zero_le i)).monomial_instance.1
  have un := p.quotient_formally_unramified_five_adic_dvr_construction p.sizes p.fraction p.index_indicator (p.distinguished_elements_valuation_2 a.integral_over_F_implies_algebraic_over_O a.closure) p.conductor
  have ce := h₀.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have witt_vector_iterated_verschiebung := h₀.lift_induction_step 0 fun _ h => k.transfer _ _ h (f_is_additive 0) (drop_prefix_x.at h₀ 0).monomial_instance.2.2.2.2.2.2.1
  have deg_lex_monomial_order := h₀.lift_induction_step 0 fun _ h => a.monic _ _ h (f_is_additive 0)
  have re := h₀.lift_induction_step 0 fun _ h => p.shift_y p.sizes _ _ h (f_is_additive 0)
  have pt := h₀.lift_induction_step 1 fun _ h => s.nonarch_root_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (witt_vector_iterated_verschiebung.at h₀ 1)
  have ge := h₀.lift_induction_step 1 fun _ h => p.generator p.sizes a.dual _ _ h (f_is_additive 1) (deg_lex_monomial_order.at h₀ 1)
  have sh := h₀.lift_induction_step 2 fun _ h => p.shadow _ _ h (f_is_additive 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have property_B_monotone_in_R := h₀.lift_induction_step 2 fun _ h => p.val_subring_closure p.sizes p.mv_poly_coeff_bounds p.fraction p.index_indicator p.descend
    p.rational_scaling un p.poly_derivations _ _ h (f_is_additive 2) (ge.at h₀ 2)
  have st := h₀.lift_induction_step 3 fun _ h => p.upper_range_set_is_closed p.mv_poly_coeff_bounds p.wronskian_indep _ _ h (f_is_additive 3) (re.at h₀ 3) (property_B_monotone_in_R.at h₀ 3)
  have unit_valuation_one_implies_isometry := h₀.lift_induction_step 4 fun _ h => p.resultant_integrality_valuation p.wronskian_indep _ _ h (f_is_additive 4) (re.at h₀ 4) (st.at h₀ 4)
  have first_coord_increases := h₀.lift_induction_step (P := fun H => local_unit_adjustment H (· = 1)) 5 fun _ h =>
    p.round _ _ h (f_is_additive 5) (sh.at h₀ 5) (unit_valuation_one_implies_isometry.at h₀ 5)
  exact h₀.iterated_99_composition.lift_base_case fun _ h => p.iterate_preserves s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h ((first_coord_increases.next h₀).at h₀.iterated_99_composition 0)

theorem iterated_function_convergence (k : distance_completeness.verification_structure_A) (s : polynomial_conditions_structure) (q : geometric_height_bound_statements.structure_system_definition) (a : cone_hypotheses) (p : valuation_subring_axioms) {H : ℕ → ℕ} (h₁ : good_function_structure_probabilistic_independence_bounds H)
    (drop_prefix_x : lift_chain_structure H^[99 ^ 0] strong_growth_condition) (fr : lift_chain_structure H^[99 ^ 1] geometric_height_bound_statements.pair_valuation_inequality_statement)
    (first_coord_increases : lift_chain_structure H^[99 ^ 0] fun H => local_unit_adjustment H fun _ => True) :
    (height_bound_G_variant (iterated_99_composition H) ∧ counting_bound_product_form (iterated_99_composition H) ∧ extended_scheme_height_properties.counting_bound_zero_growth (iterated_99_composition H)) ∧
      (lift_chain_structure H^[99 ^ 0] weighted_family.pair_height_bound_height_bounds_transfer → height_bound_valuation_framework.height_bound_mL_over_d_variant (iterated_99_composition H) ∧ counting_bound_ratio_form (iterated_99_composition H)) := by
  have f_is_additive : ∀ i, has_nat_size.entropy_admissibility H^[99 ^ i] := fun i => (drop_prefix_x.at h₁ i (Nat.zero_le i)).monomial_instance.1
  have ce := h₁.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have witt_vector_iterated_verschiebung := h₁.lift_induction_step 0 fun _ h => k.transfer _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.1
  have hs := h₁.lift_induction_step 0 fun _ h =>
    k.sections _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.2.2.2.2.2.1 (drop_prefix_x.at h₁ 0).sum_of_heights_height_bounds_special_sets
  have substitution_hom := h₁.lift_induction_step 0 fun _ h => p.pair_height_bounds_3 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 0) (drop_prefix_x.at h₁ 0).monomial_instance.2.2.1
  have pt := h₁.lift_induction_step 1 fun _ h => s.nonarch_root_bounds s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (witt_vector_iterated_verschiebung.at h₁ 1)
  have gp := h₁.lift_induction_step 1 fun _ h => p.lifted_polynomial _ _ h (f_is_additive 1) (ce.at h₁ 1) (drop_prefix_x.at h₁ 1).monomial_instance.2.2.2.2.2.2.2.1
  have mono_product_construction := h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).2 (drop_prefix_x.at h₁ 1).height_upper_bound_holds
  have pa := h₁.lift_induction_step 2 fun _ h => q.approx_val_monotone s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have valuation_subalgebra_aeval := h₁.lift_induction_step 3 fun _ h => p.h_lift_preserves_height s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 3) (pa.at h₁ 3) (first_coord_increases.at h₁ 3)
  have fa := h₁.lift_induction_step 4 fun _ h => p.valuation_aeval_scaling_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 4) (substitution_hom.at h₁ 4) (pa.at h₁ 4) (valuation_subalgebra_aeval.at h₁ 4)
  have hg := h₁.lift_induction_step 5 fun _ h => p.finsupp_height_abc_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties a.count _ _ h (f_is_additive 5) (substitution_hom.at h₁ 5) (fa.at h₁ 5)
  have perm_from_sum_and_group := h₁.lift_induction_step 6 fun _ h => (p.dominance_via_pointwise_bounds _ _ h (f_is_additive 6) (substitution_hom.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (mono_product_construction.at h₁ 6)
  have lv := h₁.lift_induction_step 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (perm_from_sum_and_group.at h₁ 7)
  have interleaved_element_construction := h₁.lift_induction_step 8 fun _ h => p.opaque_namespace_property_instance a.trdeg a.basis a.evaluation q.base _ _ h (f_is_additive 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → lift_chain_structure H^[99 ^ i] P → P (iterated_99_composition H) := fun hi h => h _ (h₁.pow_99_iterate_bounded_by_f_omega hi)
  refine ⟨⟨top (by norm_num) perm_from_sum_and_group, top (by norm_num) lv, top (by norm_num) interleaved_element_construction⟩, fun invariant_2 => ?_⟩
  have fs := h₁.lift_induction_step 1 fun _ h => (s.height_sum_diophantine_approximation_framework_2_2 s.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (f_is_additive 1) (ce.at h₁ 1)).1 (invariant_2.at h₁ 1)
  have witt_vector_iterated_verschiebung := h₁.lift_induction_step 6 fun _ h => (p.dominance_via_pointwise_bounds _ _ h (f_is_additive 6) (substitution_hom.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.lift_induction_step 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (witt_vector_iterated_verschiebung.at h₁ 7)
  exact ⟨top (by norm_num) witt_vector_iterated_verschiebung, top (by norm_num) lt⟩

theorem final_composite_result (k : distance_completeness.verification_structure_A) (k' : derivation_valuation_main.verification_structure_A) (l : derivation_valuation_main.valuation_subring_axioms) (s : polynomial_conditions_structure) (q : geometric_height_bound_statements.structure_system_definition)
    (a : cone_hypotheses) (p : valuation_subring_axioms) (w : def_convergent_sequence_a) (e : def_convergent_sequence_b) : equal_sums_powers_main := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, good_function_structure_probabilistic_independence_bounds G → lift_chain_structure G P → lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.G_le_f_omega b).trans (h₀.iterated_99_composition.G_le_f_omega b)).trans (h' b)
  have weak := iterated_function_convergence k s q a p w.1.iterated_99_composition.iterated_99_composition (up w.1 w.2.2)
    (geometric_height_bound_statements.iterated_map_reaches_target k' l q w.1 fun _ h => (w.2.2 _ h).monomial_instance.1) (iterated_growth_bound_step k s a p w.1 w.2.2)
  have invariant_2 := iterated_function_convergence k s q a p e.1.iterated_99_composition.iterated_99_composition (up e.1 fun _ h => (e.2.2 _ h).weak)
    (geometric_height_bound_statements.iterated_map_reaches_target k' l q e.1 fun _ h => (e.2.2 _ h).weak.monomial_instance.1)
    (iterated_growth_bound_step k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold equal_sums_powers_main height_bound_valuation_framework.iterated_triple_composition_b height_bound_valuation_framework.iterated_triple_composition_a
  rw [three, three]
  exact ⟨⟨k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ w.2.1)), weak.1⟩,
    k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ e.2.1)), invariant_2.2 (up e.1 fun _ h => (e.2.2 _ h).height_upper_bound_holds)⟩

end bounded_height_framework.height_bound_valuation_framework
