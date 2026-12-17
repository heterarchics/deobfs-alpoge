module
public import Proofs.iterated_tower_bounds

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure

def iterated_double_exponential (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def tower_function_3 (b : ℕ) : ℕ := iterated_double_exponential 3 b
def tower_function_8 (b : ℕ) : ℕ := iterated_double_exponential 8 b
def tower_function_60 (b : ℕ) : ℕ := iterated_double_exponential 60 b
def tower_function_4 (b : ℕ) : ℕ := iterated_double_exponential 4 b

def growing_sum_bound_conditional_valuation_agreement_relations (sum_lo_sq_times : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (sum_lo_sq_times (tower_bound_b i) + tower_function_60 i + tower_function_4 i + shifted_tetration i + 100 * (i + 1) ^ 5)

def hierarchy_bound_via_ackermann_diagonal (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  ackermann_diagonal (growing_sum_bound_conditional_valuation_agreement_relations sum_lo_sq_times) (fun b m => 2 * bounded_height_framework_2.height_bound_implications.bounded_model_framework.scaled_bound_bounded_model_framework_2 tower_bound_b geometric_bound_sequence b m) d n

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure
