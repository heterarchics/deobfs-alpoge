import Proofs.ramsey_density_complexity
import Proofs.double_exponential_tower_predicates
import Proofs.tower_function_bounds

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds

theorem bounded_complexity_property_holds : single_type_ramsey_bound E.scale_params.auxiliary_bound_definition :=
  fun _ _ hT hτ hι hn => E.scale_params.prime_extraction_property_instance E.scale_params.seq_elem hT hτ hι hn

section
variable (hL : main_implication_final) (hH : preserves_multisorted_complexity_diophantine_complexity_bounds) (hF : implication_prop_d) (hT : hydra_growth_complexity_bounds)
include hL hH hF

theorem structure_relation : multi_type_ramsey_bound witt_vector_submodule_bounds base_5ary_function := hH _ (hL _ bounded_complexity_property_holds)

theorem diophantine_approximation_exists (d t : ℕ) : diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (helper_fn_d_n d t) :=
  hF _ (structure_relation hL hH hF) d t

include hT

theorem diophantine_approximation_with_bound (d t : ℕ) : diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (helper_fn_d_n d t) ∧
    helper_fn_d_n d t < diophantine_approximation_height_bounds.sub_fin_succ 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨diophantine_approximation_exists hL hH hF d t, (hT d t).trans_le (E.hydra_growth_complexity_bounds.tower_function_monotone_in_second_arg 3 (Nat.sub_le _ _))⟩

theorem diophantine_approximation_corollary (hN : diophantine_approximation_prop_growth_bounds_diophantine) (n : ℕ) :
    diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (diophantine_approximation_exists hL hH hF 1 n)
  rwa [e] at h

end

end bounded_height_framework.tower_data_probabilistic_independence_bounds
