import Proofs.structural_bundle_lift
import Proofs.nullstellensatz_height_lift
import Proofs.auxiliary_height_bound
import Proofs.diophantine_height_bound
import Proofs.iterated_power_growth_bound
import Proofs.hensel_lift_structures

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem degree_lower_bound_by_height (f_is_additive : fast_growing_hierarchy_witness) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : step_three a i b ≤
    step_three a j b :=
  ((f_is_additive a).2.2 _ (f_is_additive a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem holds_for_large_index (s : witt_vector_height_assembly.hensel_lift_transcendence.one_structure) (span : valuation_filtration_witt_vectors.witt_filter_properties)
    (bounded : polynomial_l1_norm_height) (f_is_additive : fast_growing_hierarchy_witness)
    (aux : existence_of_Q_for_polynomial_system_witt_vector_approximation_2_2) (weight_ideal : weight_predicate_ideal) (tensor : teichmuller_lift_norm_bounds)
    (point : ∀ a, lift_chain_structure (step_three a 4) (rational_function_separation_witt_vector_approximation_2 a))
    (formula : ∀ a, lift_chain_structure (step_three a 7) (number_field_height_bound_witt_vector_approximation_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : main_height_bound_statement_witt_vector_approximation_2 a (step_three a i) :=
  witt_vector_height_assembly.hensel_lift_transcendence.point_formula_conclusion s span bounded f_is_additive aux weight_ideal tensor
      (point a _ (degree_lower_bound_by_height f_is_additive a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (degree_lower_bound_by_height f_is_additive a hi)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
