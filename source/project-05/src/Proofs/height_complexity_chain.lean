import Proofs.height_bound_conjecture_2

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds bounded_height_framework.tower_data_probabilistic_independence_bounds

theorem complexity_bound_via_height_chain (hD : conjecture_exponential_bound) (hK : conjecture_implies) (hS : triple_bound_lower) (hB : transformed_function_closed_form)
    (hA : polynomial_and_sum_bounds) (hT : quadratic_form_bounds_2) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    recursive_bound_step_height_bound_chain base_5ary_function d q t ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (tower_function_monotone_in_second_arg 3 ?_)
  have := hB d q t
  omega

theorem diophantine_lower_bound_height_bound_chain (hD : conjecture_exponential_bound) (hK : conjecture_implies) (hS : triple_bound_lower) (hB : transformed_function_closed_form) (hM : discriminant_house_bound)
    (hF : block_size_bounds) (hA : polynomial_and_sum_bounds) (hT : quadratic_form_bounds_2) (hC : multi_type_ramsey_bound witt_vector_submodule_bounds base_5ary_function) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (complexity_bound_via_height_chain hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
