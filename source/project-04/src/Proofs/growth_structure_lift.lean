import Proofs.growth_lift_preservation

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

structure good_growth_structure_lift_preservation_main_theorems (G : ℕ → ℕ) : Prop where
  good : good_function_structure_probabilistic_independence_bounds G
  pole : derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3
  dual : derivation_logarithmic_matrix.existence_dual_derivations
  ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3
  valuation_subring_3 : distance_completeness.geometric_height_bound_statements.valuation_subring_existence_statement
  rational_scaling : rational_scaling_and_valuation
  distinguished_elements_valuation_2 : derivation_valuation_transfer_lift_preservation_main_theorems
  wronskian_indep : jacobian_factorization_lift_preservation_main_theorems
  mv_poly_coeff_bounds : valuation_polynomial_factorization_lift_preservation_main_theorems
  conductor : integral_closure_via_monic_poly
  lift : existence_field_extension_field_extension_transfer
  etale : transfer_property_field_extension_transfer
  count : height_bound_specialization.bad_place_height_formula
  f_is_additive : lift_chain_structure G^[99 ^ 0] size_bound_class.entropy_admissibility
  main_result_height_bound_roth_theorem_6 : lift_chain_structure G^[99 ^ 0] finite_coefficients_bound
  integral_basis_existence_derivation_logarithmic_matrix : lift_chain_structure G^[99 ^ 0] size_bound_class.submodule_power_decomposition
  generator : lift_chain_structure G^[99 ^ 0] existence_monic_witness
  shift_y : lift_chain_structure G^[99 ^ 0] matroid_extension
  E_element_sum_zero : lift_chain_structure G^[99 ^ 0] filter_structure_shift_lift_convexity
  instance_construction_discriminant_height_main : lift_chain_structure (iterated_99_composition G)^[99 ^ 0] transcendence_height_bounds.derivation_extension_algebraic_approximation_derivation_extension
  model : lift_chain_structure (iterated_99_composition G)^[99 ^ 0] derivation_valuation_main.transcendence_basis_existence_derivation_valuation_main

structure conjunction_bundle_main_implication_framework : Prop where
  lift_preservation_theorems : main_implication_chain_lift_preservation_main_theorems
  val_factor_implies_der_subring : valuation_factorization_implies_derivation_subring
  triple_implication_lift : triple_implication_lift_preservation_main_theorems
  power : downstream_implication
  lift_invariance_2 : lift_invariance
  denominator : height_house_integral
  integral_pair_set : lift_preserves_property_a_lift_preservation_main_theorems
  lift_preservation_thms : lift_preserves_property_b_lift_preservation_main_theorems
  lift_preservation : lift_preserves_good_growth_lift_preservation_main_theorems_2
  implies_property_c : property_implies_property_c
  cut : base_implies_target_d
  lift_preservation_3 : lift_preserves_property_e_lift_preservation_main_theorems_3
  round : valuation_monomial_integrality
  lift_preservation_4 : relation_preserves_property_g_lift_preservation_main_theorems_3
  step : main_log_height_bound_2
  shrink : relation_preserves_property_i
  lift_preservation_2 : lift_preserves_property_j_lift_preservation_main_theorems
  lift_preserves_growth : lift_preserves_good_growth_with_bound
  reduce_to_single_pivot : nonvanishing_implies_normalized
  cone_normalization : logHeight_reduction
  points : consequence_variant_one
  conjunction_of_three_results : consequence_variant_two

structure polynomial_conditions_structure : Prop where
  size : size_exponential_bound
  root_pair_sep_ineq : root_pair_separation_inequality
  upper_unipotent_3x3 : squarefree_binary_form_decomposition_lift_preservation_main_theorems_2
  divisors : lift_implication_main
  integers : lift_implication_to_lift_preservation_main_theorems_2
  complex : lift_implication_from
  lift_implies_root_sep : lift_implication_root_sep_to
  monic : lift_implication_to_lift_preservation_main_theorems_3
  liouville_approximation_bound_via_liouville_constant_formula : lift_implication_conditional_on_height_bounds
  lift_preservation_main : lift_implication_conditional_on_root_pair_lift_preservation_main_theorems_3
  specific_integral_property_two : lift_implication_conditional_on_binary_form
  canonical : lift_implication_divisor_condition
  powers : conjecture_statement_d3

variable {G : ℕ → ℕ}

theorem iterated_growth_result (t : good_growth_structure_lift_preservation_main_theorems G) (p : conjunction_bundle_main_implication_framework) (triple_from_pair : valuation_bound_on_derivations_height_bound_conjectures_3_3) :
    lift_chain_structure (iterated_99_composition (iterated_99_composition (iterated_99_composition (iterated_99_composition G))))^[99 ^ 1] degree_balance_existence := by
  have h₀ := t.good
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have h₃ := h₂.iterated_99_composition
  have h₄ := h₃.iterated_99_composition
  have pl := p.lift_preservation_theorems t.rational_scaling t.distinguished_elements_valuation_2 t.wronskian_indep
  have ul := h₀.lift_induction_step 0 fun _ h => p.lift_invariance_2 t.conductor _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have substitution_hom := h₀.lift_induction_step 0 fun _ h => p.integral_pair_set t.pole _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.lift_induction_step 1 fun _ h =>
    p.lift_preservation_thms pl _ _ h (t.f_is_additive.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (substitution_hom.at h₀ 1)
  have curry_pair := h₀.lift_induction_step 0 fun _ h => p.cut _ _ h (t.f_is_additive.at h₀ 0)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => p.round t.wronskian_indep (p.val_factor_implies_der_subring t.mv_poly_coeff_bounds) _ _ h (t.f_is_additive.at h₀ 0)
    (t.shift_y.at h₀ 0) (t.E_element_sum_zero.at h₀ 0)
  have l₁ := t.f_is_additive.next h₀
  have sf := h₁.lift_induction_step 0 fun _ h => p.lift_preservation t.dual t.ext t.valuation_subring_3 _ _ h (l₁.at h₁ 0)
    ((t.main_result_height_bound_roth_theorem_6.next h₀).at h₁ 0) (t.instance_construction_discriminant_height_main.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.lift_induction_step 1 fun _ h => p.lift_preservation_3 _ _ h (l₁.at h₁ 1) ((t.main_result_height_bound_roth_theorem_6.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.implies_property_c t.pole _ ((t.integral_basis_existence_derivation_logarithmic_matrix.next h₀).at h₁ 1))
  have rw := h₁.lift_base_case fun _ h => p.lift_preservation_4 _ _ h ((first_coord_increases.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.lift_induction_step 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((curry_pair.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.lift_base_case fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.lift_induction_step 0 fun _ h => p.lift_preservation_2 triple_from_pair (p.power (p.triple_implication_lift t.distinguished_elements_valuation_2 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem comparison_growth_result (t : good_growth_structure_lift_preservation_main_theorems G) (p : conjunction_bundle_main_implication_framework) (fiber_sum_bound_chart_section_projection : adelic_structure.conductor_properties_conjecture) {G₀ H : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds H)
    (h_subfield_le : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : lift_chain_structure H^[99 ^ 1] degree_balance_existence) :
    (height_bound_valuation_framework.height_bound_mL_over_d_variant G₀ → lift_chain_structure (iterated_99_composition (iterated_99_composition H))^[99 ^ 1] (bounded_model_framework transfinite_diameter_bound_number_field)) ∧
      (complexity_bound_def G₀ → lift_chain_structure (iterated_99_composition (iterated_99_composition H))^[99 ^ 1] (bounded_model_framework fun d _ => transfinite_diameter_bound_normalized d)) := by
  have h₁ := h₀.iterated_99_composition
  have f_is_additive : lift_chain_structure H^[99 ^ 0] size_bound_class.entropy_admissibility := fun _ h => t.f_is_additive _ fun b => (le b).trans (h b)
  have component_2 := p.lift_preserves_growth t.count fiber_sum_bound_chart_section_projection G₀ _ _ (fun b => (h_subfield_le b).trans (h₀.lift_iterated_bound (Nat.zero_le 1) b))
    (h₀.lift_from_iterate_dominates 1 (h₀.pow_99_iterate_bounded_by_f_omega (by norm_num))) (f_is_additive.at h₀ 1) (small.at h₀ 1)
  have de := p.reduce_to_single_pivot t.lift t.etale t.dual t.ext _ h₁ ((f_is_additive.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.iterated_99_composition.lift_induction_step 0 fun _ h => p.points fiber_sum_bound_chart_section_projection p.cone_normalization _ _ _ h₁ h de (component_2.1 v),
    fun v => h₁.iterated_99_composition.lift_induction_step 0 fun _ h => p.conjunction_of_three_results fiber_sum_bound_chart_section_projection p.cone_normalization _ _ _ h₁ h de (component_2.2 v)⟩

theorem polynomial_growth_transfer (s : polynomial_conditions_structure) (local_contribution : heights_valuations_kahler.dixon_lower_bound_dixon_abc_height_bounds_3) (lower : heights_valuations_kahler.exceptional_set_bound_dixon_abc_height_bounds) (h₀ : good_function_structure_probabilistic_independence_bounds G)
    (linear_form_of_set : lift_chain_structure G^[99 ^ 1] (bounded_model_framework transfinite_diameter_bound_number_field)) : lift_chain_structure (iterated_99_composition G) (bounded_model_framework conjunction_all_bounds) := by
  have up : ∀ {P Q} (i : ℕ), lift_implication P Q → lift_chain_structure G^[99 ^ i] (bounded_model_framework P) → lift_chain_structure G^[99 ^ (i + 1)] (bounded_model_framework Q) :=
    fun i y f => h₀.lift_induction_step i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have inverse_determinant_scalar := up 1 s.divisors linear_form_of_set
  have quotient_finite_rank := up 3 s.lift_implies_root_sep (up 2 s.complex inverse_determinant_scalar)
  have specialized_dimension := up 4 (s.lift_preservation_main s.size s.root_pair_sep_ineq) quotient_finite_rank
  have sc_nnreal := up 5 (s.specific_integral_property_two s.size s.upper_unipotent_3x3) specialized_dimension
  intro G' h g d hd
  exact ⟨linear_form_of_set.next h₀ (by norm_num) G' h g d hd, inverse_determinant_scalar.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers linear_form_of_set).next h₀ (by norm_num) G' h g d hd, quotient_finite_rank.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic quotient_finite_rank).next h₀ (by norm_num) G' h g d hd, (up 4 (s.liouville_approximation_bound_via_liouville_constant_formula s.size) quotient_finite_rank).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical local_contribution lower) inverse_determinant_scalar).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨specialized_dimension.next h₀ (by norm_num) G' h g d hd h₃, sc_nnreal.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers sc_nnreal).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
