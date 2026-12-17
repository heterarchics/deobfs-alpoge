import Proofs.function_composition_qt

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds

def conjecture_exponential_bound : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * iterated_function_qt q t ≤ 2 ^ (sum_d_q_helper d q t + 6)

def conjecture_implies : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * iterated_function_qt q t ≤ 2 ^ (sum_d_q_helper d q t + 6) →
  equiv_structure 1 (sum_d_q_helper d q t) 40 (helper_composition_qt q t + 1)

def triple_bound_lower : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * iterated_function_qt q t ≤ 2 ^ (sum_d_q_helper d q t + 6) →
  equiv_structure 1 (sum_d_q_helper d q t) 40 (helper_composition_qt q t + 1) → equiv_structure 1 (sum_d_q_helper d q t) 100 (helper_triple_composition d q t)

def step_two_height_bound : Prop := ∀ d q t : ℕ, 3 ≤ q → equiv_structure 1 (sum_d_q_helper d q t) 100 (helper_triple_composition d q t) →
  equiv_structure 7 (sum_d_q_helper d q t) 300 (helper_full_composition d q t)

def transformed_function_closed_form : Prop := ∀ d q t : ℕ, sum_d_q_helper d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def discriminant_house_bound : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → height_lower_bound_property_height_bound_framework_4 d q δ A → height_lower_bound_property_height_bound_framework_4 d q δ A'

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
