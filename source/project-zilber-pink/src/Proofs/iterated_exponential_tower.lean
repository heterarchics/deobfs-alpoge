module
public import Proofs.iterated_tower_bounds_2

@[expose] public section

namespace bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure

def iterated_double_exponential (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def tower_function_3 (b : ℕ) : ℕ := iterated_double_exponential 3 b
def tower_function_8 (b : ℕ) : ℕ := iterated_double_exponential 8 b
def tower_function_60 (b : ℕ) : ℕ := iterated_double_exponential 60 b
def tower_function_4 (b : ℕ) : ℕ := iterated_double_exponential 4 b

def growing_sum_bound_conditional_valuation_agreement_relations (entropy_bound_function : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (entropy_bound_function (tower_bound_b i) + tower_function_60 i + tower_function_4 i + shifted_tetration i + 100 * (i + 1) ^ 5)

def hierarchy_bound_via_ackermann_diagonal (entropy_bound_function : ℕ → ℕ) (bounded_iff_threshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  ackermann_diagonal (growing_sum_bound_conditional_valuation_agreement_relations entropy_bound_function) (fun b m => 2 * bounded_height_framework.height_bound_implications.bounded_model_framework.scaled_bound_bounded_model_framework_2 tower_bound_b bounded_iff_threshold b m) d n

end bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure
