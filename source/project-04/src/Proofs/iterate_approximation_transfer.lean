import Proofs.growth_structure_lift
import Proofs.triple_lift_preservation
import Proofs.bounded_degree_polynomials
import Proofs.height_iterated_derivative_approximation
import Proofs.approximability_minpoly_degree
import Proofs.approximation_derivation_lift
import Proofs.approximation_degree_extension
import Proofs.wronskian_dual_height_bound
import Proofs.prime_localization_dvr
import Proofs.derivation_valuation_root
import Proofs.poly_coeff_valuation_bound
import Proofs.root_valuation_existence
import Proofs.derivation_extension_2
import Proofs.derivation_valuation_propagation
import Proofs.iterate_growth_divisibility
import Proofs.jacobian_modified_derivation
import Proofs.jacobian_matrix_transfer
import Proofs.bad_place_height_formula
import Proofs.computable_height_bounds
import Proofs.double_step_valuation_ring
import Proofs.valuation_comap_algebraic_indep
import Proofs.transcendence_basis_complexity
import Proofs.mv_poly_partial_derivative
import Proofs.integral_valuation_criterion
import Proofs.commensurability_of_powers
import Proofs.valuation_subring_separation_2
import Proofs.rational_scaling_valuation
import Proofs.distinguished_elements
import Proofs.integral_closure_adjoin
import Proofs.iterated_derivation_valuation
import Proofs.poisson_bracket_derivation
import Proofs.wronskian_independence
import Proofs.bounded_dependence_growth
import Proofs.mv_poly_field_evaluation
import Proofs.valuation_subring_closure
import Proofs.valuation_subring_preservation

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.height_bound_valuation_framework

theorem hypotheses_imply_conclusion {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : lift_chain_structure G^[99 ^ 0] size_bound_class.entropy_admissibility) : good_growth_structure_lift_preservation_main_theorems (iterated_99_composition G) := by
  have h₁ := h₀.iterated_99_composition
  have l := derivation_valuation_main.seq_elem
  have lb := trivial_height_bound_valuation_framework (main_implication_framework.main_implication_chain_2 main_implication_framework.root_valuation_transfer_holds main_implication_framework.polynomial_coefficient_valuation_bound_holds main_implication_framework.choose_close_root)
    main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_3
  have un := main_result_39 bit_complexity_bound_alias integral_element_in_valuation_ring_main commensurability_instance lb integral_closure_via_monic_poly_result
  have valuation_power_of_uniformizer := l.pole (l.finite derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2 l.place)
  have ce := h₀.lift_induction_step 0 fun _ h => transcendence_height_bounds.lift_preserves_finiteness _ _ h
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => transcendence_height_bounds.step_base_auxiliary_bound_instance _ _ h (f_is_additive.at h₀ 0)
  have det_of_composed_matrix := h₀.lift_induction_step 0 fun _ h => transcendence_height_bounds.lift_preserves_minpoly_degree_bound _ _ h (f_is_additive.at h₀ 0)
  have fa := h₀.lift_induction_step 1 fun _ h => transcendence_height_bounds.lift_preserves_factorization_transcendental _ _ h (f_is_additive.at h₀ 1) (first_coord_increases.at h₀ 1)
  have al := h₀.lift_induction_step 1 fun _ h => l.instance_construction_discriminant_height_main valuation_power_of_uniformizer _ _ h (f_is_additive.at h₀ 1) (ce.at h₀ 1) (det_of_composed_matrix.at h₀ 1)
  have pointwise_sum_lift := h₀.lift_induction_step 2 fun _ h => l.simple _ _ h (f_is_additive.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have deg_lex_monomial_order := h₀.lift_induction_step 0 fun _ h => Field.field_prop_lift_preserves_minimal_polynomial _ _ h (f_is_additive.at h₀ 0)
  have re := h₀.lift_induction_step 0 fun _ h => degree_transfer_for_shifted_sequence_height_bound_valuation_framework bit_complexity_bound_alias _ _ h (f_is_additive.at h₀ 0)
  have ge := h₀.lift_induction_step 1 fun _ h =>
    inductive_step_for_main_existence bit_complexity_bound_alias derivation_logarithmic_matrix.dual_exists_theorem _ _ h (f_is_additive.at h₀ 1) (deg_lex_monomial_order.at h₀ 1)
  have sum_derivations_apply_distributes := h₀.lift_induction_step 2 fun _ h => seven_hypotheses_prop_chain bit_complexity_bound_alias valuation_polynomial_factorization_holds integral_element_in_valuation_ring_main commensurability_instance
    holds_height_bound_valuation_framework nonzero_coord_implies_valuation_subring un main_theorem_30 _ _ h (f_is_additive.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.lift_induction_step 3 fun _ h =>
    main_theorem_height_bound_valuation_framework valuation_polynomial_factorization_holds derivation_existence_for_independent_tuples_main _ _ h (f_is_additive.at h₀ 3) (re.at h₀ 3) (sum_derivations_apply_distributes.at h₀ 3)
  exact ⟨h₁, derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2, derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix, derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2,
    distance_completeness.geometric_height_bound_statements.double_step_valuation_ring_nonvanishing derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2 l.place distance_completeness.geometric_height_bound_statements.valuation_rank_comap_trivial,
    nonzero_coord_implies_valuation_subring, lb, derivation_existence_for_independent_tuples_main, valuation_polynomial_factorization_holds, integral_closure_via_monic_poly_result, Field.existence_of_field_extension_field_extension_transfer,
    Field.main_result_70, height_bound_specialization.bad_place_height_formula_main_result, f_is_additive.next h₀, ce.next h₀,
    h₀.lift_base_case fun _ h => size_bound_class.main_result_instance_algebraic_independence_bounding _ _ h (f_is_additive.at h₀ 0).1 (f_is_additive.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.lift_base_case fun _ h => transcendence_height_bounds.main_result_40 main_implication_framework.root_valuation_transfer_holds main_implication_framework.polynomial_coefficient_valuation_bound_holds main_implication_framework.choose_close_root _ _ h
      ((f_is_additive.next h₀).at h₁ 0) ((first_coord_increases.next h₀).at h₁ 0) ((det_of_composed_matrix.next h₀).at h₁ 0),
    h₁.lift_base_case fun _ h => l.model _ _ h ((f_is_additive.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((pointwise_sum_lift.next h₀).at h₁ 0)⟩

theorem eleven_fold_iterate_satisfies_approximation (p : reduction_axioms.conjunction_bundle_main_implication_framework) (s : polynomial_conditions_structure) (fiber_sum_bound_chart_section_projection : adelic_structure.conductor_properties_conjecture) (local_contribution : heights_valuations_kahler.dixon_lower_bound_dixon_abc_height_bounds_3)
    (lower : heights_valuations_kahler.exceptional_set_bound_dixon_abc_height_bounds) (triple_from_pair : valuation_bound_on_derivations_height_bound_conjectures_3_3) {G₀ G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (h_subfield_le : ∀ b, G₀ b ≤ G b) :
    (height_bound_valuation_framework.height_bound_mL_over_d_variant G₀ → lift_chain_structure (iterated_99_composition^[11] G) (bounded_model_framework conjunction_all_bounds)) ∧
      (complexity_bound_def G₀ → lift_chain_structure (iterated_99_composition^[11] G) (bounded_model_framework fun d _ => transfinite_diameter_bound_normalized d)) := by
  have t := hypotheses_imply_conclusion (h₀.iterate_f_omega_is_fast_growing 3) fun _ h => triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_subfield_le b).trans (h₀.iterate_f_omega_monotone 0 3 b)).trans ((h₀.iterate_f_omega_is_fast_growing 3).G_le_f_omega b)
  have h_iterate_expand : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_iterate_expand]
  generalize iterated_99_composition (iterated_99_composition^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.iterated_99_composition
  have up := fun b => (((h₄.G_le_f_omega b).trans (h₄.iterated_99_composition.G_le_f_omega b)).trans (h₄.iterated_99_composition.iterated_99_composition.G_le_f_omega b)).trans
    (h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.G_le_f_omega b)
  have linear_form_of_set := comparison_growth_result t p fiber_sum_bound_chart_section_projection h₈ (fun b => (le b).trans (up b)) up (iterated_growth_result t p triple_from_pair)
  exact ⟨fun v => polynomial_growth_transfer s local_contribution lower h₈.iterated_99_composition.iterated_99_composition (linear_form_of_set.1 v),
    fun v _ h => linear_form_of_set.2 v _ fun b => (h₈.iterated_99_composition.iterated_99_composition.pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans (h b)⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
