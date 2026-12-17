import Proofs.successor_property_hypotheses
import Proofs.derivative_height_bound
import Proofs.hensel_lift_structures

namespace bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle

theorem power_bound_U_sixty (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : step_three a i b ≤ step_three a j b :=
  ((f_is_additive a).2.2 _ (f_is_additive a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem for_large_index (s : One.one_structure) (span : abelian_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (bounded : polynomial_l1_norm_height) (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors)
    (aux : wit_good_polynomial_existence) (weight_ideal : weight_predicate_ideal) (tensor : teichmuller_lift_norm_bounds)
    (point : ∀ a, lift_chain_structure (step_three a 4) (symmetry_extension_statement a)) (formula : ∀ a, lift_chain_structure (step_three a 7) (witt_vector_height_bound_number_field_approximation_and_witt_vectors a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : main_estimate_number_field_approximation_and_witt_vectors a (step_three a i) :=
  One.one_main_theorem s span bounded f_is_additive aux weight_ideal tensor (point a _ (power_bound_U_sixty f_is_additive a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (power_bound_U_sixty f_is_additive a hi)

structure auxiliary_structure_bundle : Prop where
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : induction_scheme_wrapper_number_field_approximation_and_witt_vectors system_height_bound_height_bound_implication_chain
  bound_with_fin_indices : induction_scheme_wrapper_number_field_approximation_and_witt_vectors nondeg_jacobian_and_lift
  quot : growth_condition_cubic
  gradient : growth_condition_quadratic_plus_monotone
  triple_from_pair : exponential_bound_holds_number_field_approximation_and_witt_vectors_2
  exists_derivations_with_range_and_nonvanishing_conditions : main_implication_chain_number_field_approximation_and_witt_vectors_2
  point : transfer_number_field_approximation_and_witt_vectors_3
  height_one_set : transfer_number_field_approximation_and_witt_vectors_4
  field : transfer_number_field_approximation_and_witt_vectors_5
  dual : main_conclusion_number_field_approximation_and_witt_vectors
  dominance_via_pointwise_bounds : universal_number_field_approximation_and_witt_vectors

theorem main_height_bound_and_derivative_vanishing (s : main_result_hypotheses_bundle) (t : auxiliary_structure_bundle) (zeros : option_elimination_reduction.hilbert_nullstellensatz_statement) (dual : dual_derivations_exist_diophantine_approximation_framework_2)
    (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (sum : chart_data_matrix_quadratic_forms.product_absolute_values) (count : chart_data_matrix_quadratic_forms.bad_place_height_formula)
    (frames : height_bound_with_explicit_error) : height_bound_instance ∧ derivative_vanishing_condition_number_field_approximation_and_witt_vectors :=
  ⟨t.dominance_via_pointwise_bounds dual ext _ _ (t.dual s.f_is_additive sum count t.bound_with_fin_indices s.kernel s.parameters t.point t.height_one_set t.field t.quot frames),
    t.exists_derivations_with_range_and_nonvanishing_conditions s.f_is_additive t.nonempty_extension_existence_valuation_ideal_multiplicative_properties t.quot t.gradient (t.triple_from_pair zeros) frames⟩

end bounded_height_framework.V.four_distinct_indices
