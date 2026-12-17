import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds

theorem bound_on_height_bound_chain (hD : conjecture_exponential_bound) (hK : conjecture_implies) (hS : triple_bound_lower) (hT : step_two_height_bound)
    (hB : transformed_function_closed_form) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    helper_full_composition d q t ≤ diophantine_approximation_height_bounds.sub_fin_succ 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (tower_function_monotone_in_second_arg 9 (hB d q t))

theorem transfer_bound_to_explicit (hD : conjecture_exponential_bound) (hK : conjecture_implies) (hS : triple_bound_lower) (hT : step_two_height_bound)
    (hB : transformed_function_closed_form) (hM : discriminant_house_bound) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (helper_full_composition d q t)) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (bound_on_height_bound_chain hD hK hS hT hB hq d t)) hF

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
