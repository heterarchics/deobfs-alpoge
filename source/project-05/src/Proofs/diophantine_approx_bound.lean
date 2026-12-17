import Proofs.diophantine_approximation_4
import Proofs.cardinality_complexity_bounds
import Proofs.bounded_height_conjecture_2
import Proofs.tower_function_bounds_2
import Proofs.size_degree_exponential_bounds
import Proofs.quadratic_form_bound_chain
import Proofs.ramsey_multisorted

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open diophantine_approximation_height_bounds

theorem bound_for_scaled_opaque_expr (d t : ℕ) : extended_graph_type d (1 / (t + 1)) (helper_fn_d_n d t) ∧
    helper_fn_d_n d t < sub_fin_succ 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  diophantine_approximation_with_bound hilbert_nullstellensatz_core.field_extension_data.trivial_implication_wrapper opaque_main_theorem_diophantine_complexity_bounds bounded_height_conjecture_implication (free_implies_next_level size_degree_bounds_holds) d t

theorem diophantine_approx_nat_valued (d t : ℕ) : extended_graph_type d (1 / (t + 1)) (sub_fin_succ 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((bound_for_scaled_opaque_expr d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (bound_for_scaled_opaque_expr d t).2.le) (zero_le_one.trans (height_bound_monomial_system.discriminant_log_bound_at_least_one_height_bound_monomial_system F))))

theorem diophantine_approx_natural (n : ℕ) : abc_inequality (1 / (n + 1)) (sub_fin_succ 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  diophantine_approximation_corollary hilbert_nullstellensatz_core.field_extension_data.trivial_implication_wrapper opaque_main_theorem_diophantine_complexity_bounds bounded_height_conjecture_implication (free_implies_next_level size_degree_bounds_holds) diophantine_approximation_prop_ramsey_complexity_bounds n

end bounded_height_framework.tower_data_probabilistic_independence_bounds
