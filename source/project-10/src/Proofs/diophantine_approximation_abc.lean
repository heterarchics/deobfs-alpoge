import Proofs.bounded_height_conjecture
import Proofs.diophantine_approximation_growth
import Proofs.diophantine_growth_bounds_2
import Proofs.iterated_quadratic_form_bounds
import Proofs.eigenvalue_transfer
import Proofs.combinatorial_counting_bound
import Proofs.cardinality_complexity_bounds

namespace bounded_height_framework.eventually_rat_approximation_pow4
open E weighted_degree_support

section
variable (hS : auxiliary_vanishing_condition_B bound_d_n_M) (hL : lattice_approximation_construction.main_hypothesis_statement_lattice_approximation_construction)
include hS hL

theorem structure_relation : tower_data_probabilistic_independence_bounds.multi_type_ramsey_bound witt_vector_submodule_bounds base_5ary_function :=
  tower_data_probabilistic_independence_bounds.opaque_main_theorem_diophantine_complexity_bounds _ (hilbert_nullstellensatz_core.transcendence_size_parameter.opaque_property_implication hilbert_nullstellensatz_core.transcendence_size_parameter.bounded_cardinality_statement_main hS _ (implies_bounded_complexity_main (to_fin_n hL)))

variable (hC : monic_polynomial_factorization_bound witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound bound_l)
include hC

theorem approximation_rate_bound (d t : ℕ) : diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (complexity_bound_with_B base_5ary_function d t) :=
  bounded_height_conjecture_implication hC _ (structure_relation hS hL) d t

theorem diophantine_approximation_instance (n : ℕ) : diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := diophantine_approximation_prop_ramsey_complexity_bounds n _ _ (degree_bound_g 1 n) (approximation_rate_bound hS hL hC 1 n)
  rwa [e] at h
end

end bounded_height_framework.eventually_rat_approximation_pow4
