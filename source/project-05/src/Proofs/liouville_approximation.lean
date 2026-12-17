import Proofs.diophantine_approximation_abc
import Proofs.local_solvability_conjecture
import Proofs.diophantine_conditions

namespace bounded_height_framework.eventually_rat_approximation_pow4
open E weighted_degree_support

theorem liouville_approximation_exists (hL : lattice_approximation_construction.main_hypothesis_statement_lattice_approximation_construction) (d t : ℕ) :
    diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (complexity_bound_with_B base_5ary_function d t) :=
  approximation_rate_bound property_holds_weighted_degree_support_2 hL single_property_from_conjunction d t

theorem liouville_approximation_naturals (hL : lattice_approximation_construction.main_hypothesis_statement_lattice_approximation_construction) (n : ℕ) :
    diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  diophantine_approximation_instance property_holds_weighted_degree_support_2 hL single_property_from_conjunction n

theorem liouville_number_exists (hL : lattice_approximation_construction.main_hypothesis_statement_lattice_approximation_construction) : diophantine_approximation_height_bounds.forall_n_diophantine_condition_def ∧ diophantine_approximation_height_bounds.forall_d_t_diophantine_condition_def :=
  ⟨liouville_approximation_naturals hL, fun d t F _ _ hF x h0 h1 => (liouville_approximation_exists hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((degree_bound_g d t).le.trans
      (E.hydra_growth_complexity_bounds.tower_function_monotone_in_second_arg 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (height_bound_monomial_system.discriminant_log_bound_at_least_one_height_bound_monomial_system F))))⟩

end bounded_height_framework.eventually_rat_approximation_pow4
