import Proofs.uniform_bound_conjecture
import Proofs.double_implication_main
import Proofs.power_bound_threshold_existence
import Proofs.scaled_rule_transfer
import Proofs.diophantine_approx_bound_3
import Proofs.power_two_error_bounds
import Proofs.diophantine_complexity
import Proofs.weighted_degree_support_4
import Proofs.good_poly_uniform_bound
import Proofs.coprime_log_inequality

namespace bounded_height_framework_2.power_of_two_bounds_2

variable (proportional_iff_index_equivalence : unitary_approximation_setup error_bound_expression_power_of_two_bounds) (lifts : E.main_result_estimates.main_approximation_hypothesis_main_result_estimates_2)
include proportional_iff_index_equivalence lifts

theorem multisorted_complexity_property_instance : adelic_transcendence_setup.multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (base_5ary_function exponential_growth_bound_power_of_two_bounds) :=
  main_result_under_hypotheses_power_of_two_bounds weighted_degree_support.property_holds_weighted_degree_support_2 @proportional_iff_index_equivalence implies_bounded_complexity_main trivial_implication_wrapper adelic_transcendence_setup.opaque_main_theorem_diophantine_complexity_bounds
    (double_implication_to_main_goal_proved threshold_existence_proof (main_hypothesis_implies_combinatorial_existence @lifts))

theorem inductive_two_properties_conclusion
    (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : ∀ B, adelic_transcendence_setup.multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 B → ∀ j, 2 ≤ j → adelic_transcendence_setup.log_product_lower_bound_diophantine_complexity_bounds j (adelic_transcendence_setup.eval_with_offset B j))
    (size : adelic_transcendence_setup.size_exponential_bound) (nat : adelic_transcendence_setup.diophantine_approximation_implication) (h : adelic_transcendence_setup.main_implication_log_bound) :
    diophantine_approximation_height_bounds.forall_n_condition ∧ diophantine_approximation_height_bounds.coprime_log_inequality_diophantine_approximation_height_bounds :=
  have above := nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz _ (multisorted_complexity_property_instance @proportional_iff_index_equivalence @lifts)
  ⟨approximation_from_hypotheses_power_of_two_bounds above (size_bound_implies_iterated_bound_proof size depth_bound_estimate_holds) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_bound_from_main_at_12_78 above (size_bound_implies_iterated_bound_proof size depth_bound_estimate_holds) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem uniform_bound_implies_divisibility (is_scalar_tower_map : uniform_bound_conjecture) : diophantine_approximation_height_bounds.bounded_valuation_extension_predicate := fun d t F _ _ hF x h0 h1 =>
  (approximation_rate_bound (witt_vector_weighted_frobenius.homogeneous_implies_uniform_bound weighted_degree_support.elim) (multisorted_complexity_property_instance @proportional_iff_index_equivalence @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (is_scalar_tower_map d t))
      (zero_le_one.trans (number_field_data.unit_lower_bound F))))

end bounded_height_framework_2.power_of_two_bounds_2
