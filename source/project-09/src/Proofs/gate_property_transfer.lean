module
public import Proofs.iterated_property_transfer
public import Proofs.triple_lift_preservation
public import Proofs.algebraic_independence_lift_bounds
public import Proofs.jacobian_det_divisibility
public import Proofs.growth_bound_monotonicity
public import Proofs.single_lift_elimination_bound

@[expose] public section

namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field

theorem gate_implies (gate : triple_lift_gate_property) : property_transfer_statement := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.iterated_99_composition
  have h₀ : good_function_structure_probabilistic_independence_bounds (iterated_99_composition (iterated_99_composition (iterated_99_composition G))) := g₁.iterated_99_composition.iterated_99_composition
  have la : lift_chain_structure (iterated_99_composition (iterated_99_composition (iterated_99_composition G)))^[99 ^ 0] bounded_complexity_framework.entropy_admissibility := fun _ h => triple_lift_preserves_property _ _ ⟨g₀, h⟩
  have entropy_bound_m : lift_chain_structure (iterated_99_composition (iterated_99_composition (iterated_99_composition G)))^[99 ^ 0] main_bounding_property := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.lift_induction_step 0 fun _ h => bounded_complexity_framework.main_result_bounded_complexity_framework_2 _ _ h
  have valuation_subalgebra_aeval := g₁.lift_base_case fun _ h => bounded_complexity_framework.base_case_preserves_bounded_determinant_bounded_complexity_framework _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.iterated_99_composition
  have valuation_subalgebra_aeval := valuation_subalgebra_aeval.next g₁.iterated_99_composition
  have cr := h₀.lift_induction_step 0 fun _ h => bounded_complexity_framework.lift_preserves_prop_f_algebraic_independence_bounding _ _ h (am.at h₀ 0) (valuation_subalgebra_aeval.at h₀ 0)
  have he := h₀.lift_induction_step 0 fun _ h => lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ h
  have ta := h₀.lift_induction_step 0 fun _ h => lift_preserves_property_b_main _ _ h
  have proj_omega_action := h₀.lift_induction_step 0 fun _ h => field_prop_lift_preservation _ _ h (la.at h₀ 0)
  have residue_ring_hom_residue_ring_homomorphism := h₀.lift_induction_step 1 fun _ h => field_prop_lift_preserves_height_bound _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.lift_induction_step 0 fun _ h => field_lift_preserves_derivation_closure _ _ h (la.at h₀ 0)
  have ge := h₀.lift_induction_step 0 fun _ h => field_prop_lift_preserves_minimal_polynomial _ _ h (la.at h₀ 0)
  have ex := h₀.lift_induction_step 0 fun _ h => field_lift_preserves_discriminant _ _ h (la.at h₀ 0)
  have deg_lex_monomial_order := h₀.lift_induction_step 1 fun _ h =>
    field_combined_lift_preservation integral_over_ideal.ideal_preservation_property_holds integral_over_ideal.valuation_transfer_property_main integral_over_ideal.valuation_structure_transfer_polynomial_eliminability_2
      (field_basis_decomposition_holds integral_over_ideal.matrix_permutation_nonsingular_polynomial_eliminability_2) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.lift_induction_step 2 fun _ h => field_discriminant_holds _ _ h (la.at h₀ 2) (deg_lex_monomial_order.at h₀ 2) (entropy_bound_m.at h₀ 2)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => field_prop_lift_preserves_integral_bound _ _ h (la.at h₀ 0)
  have co := h₀.lift_induction_step 1 fun _ h =>
    main_theorem_combined_lift_preservation (field_transcendence_basis_implication derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2)
      (derivation_logarithmic_matrix.opaque_self_reference_theorem (derivation_logarithmic_matrix.place_condition_main derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix derivation_logarithmic_matrix.derivation_valuation_bound_result_derivation_logarithmic_matrix
        derivation_logarithmic_matrix.integral_basis_existence_derivation_logarithmic_matrix derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2))
      derivation_logarithmic_matrix.wronskian_nonvanishing_projection_holds derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 _ _ h (la.at h₀ 1) (de.at h₀ 1) (first_coord_increases.at h₀ 1)
  have span_2 := h₀.lift_induction_step 0 fun _ h => implication_chain_step_13_height_bound_implication_chain_3 _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (first_coord_increases.next h₀) _ hG.2, (proj_omega_action.next h₀) _ hG.2, (residue_ring_hom_residue_ring_homomorphism.next h₀) _ hG.2, (span_2.next h₀) _ hG.2⟩

end bounded_height_framework.V.height_bound_framework_2
