import Proofs.combinatorial_weight_encoding
import Proofs.cardinality_index_bounds
import Proofs.approximation_bound_conjecture
import Proofs.power_of_two_bounds
import Proofs.exponent_power_of_two_bound
import Proofs.scaled_rule_transfer
import Proofs.power_two_error_bounds
import Proofs.homogeneous_component_vanishing
import Proofs.witt_vector_polynomial_2
import Proofs.abc_log_inequality

namespace bounded_height_framework.power_of_two_bounds_2

variable (exists_with_subfield_closure : unitary_approximation_setup error_bound_expression_power_of_two_bounds) (lifts : E.main_result_estimates.diophantine_approximation_universal_bound)
include exists_with_subfield_closure lifts

theorem specific_property_instance : adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds (lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds) :=
  main_result_under_hypotheses_power_of_two_bounds weighted_degree_support.property_holds_weighted_degree_support_2 @exists_with_subfield_closure implies_bounded_complexity_main multivariate_polynomial_homogeneous.combinatorial_weight_encoding.main_implication_final_trivial multivariate_polynomial_homogeneous.witt_vector_weight_filtrations.trivial_consequence_of_multisorted_complexity
    (main_theorem_2 threshold_existence_proof (approximation_implies_combinatorial_existence_power_of_two_bounds_3 @lifts))

theorem inductive_two_properties_conclusion
    (max_distance : ∀ B, adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds B → ∀ j, 2 ≤ j → adelic_transcendence_setup.log_product_lower_bound_diophantine_complexity_bounds j (adelic_transcendence_setup.eval_with_offset B j))
    (size : adelic_transcendence_setup.size_exponential_bound) (nat : adelic_transcendence_setup.diophantine_approximation_property_diophantine_complexity_bounds_2) (h : adelic_transcendence_setup.main_implication_log_bound) :
    diophantine_approximation_height_bounds.forall_n_condition ∧ diophantine_approximation_height_bounds.coprime_log_inequality_diophantine_approximation_height_bounds :=
  have above := max_distance _ (specific_property_instance @exists_with_subfield_closure @lifts)
  ⟨approximation_from_hypotheses_power_of_two_bounds above (opaque_equality_instance_2 size depth_bound_estimate_holds) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_bound_from_main_at_12_78 above (opaque_equality_instance_2 size depth_bound_estimate_holds) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem conditional_property (sub_fin_succ : uniform_bound_conjecture) : diophantine_approximation_height_bounds.bounded_valuation_extension_predicate := fun d t F _ _ hF x h0 h1 =>
  (approximation_theorem_power_of_two_bounds (witt_vector_weighted_frobenius.implication_to_witt_vector_weighted_frobenius weighted_degree_support.elim) (specific_property_instance @exists_with_subfield_closure @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sub_fin_succ d t))
      (zero_le_one.trans (multivariate_polynomial_homogeneous.discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F))))

end bounded_height_framework.power_of_two_bounds_2
