import Proofs.height_diophantine_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
  bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def step_increment_witt_vector_valuation_filtration_3 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def tower_level_definition (d L : ℕ) : ℕ := step_three d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def iterated_growth_function_algebraic_height_bounds_5 (d n L : ℕ) : ℕ := explicit_constant_formula_witt_vector_valuation_filtration_3 (bounded_height_framework_2.One.degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def main_product (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => step_three d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ iterated_growth_function_algebraic_height_bounds_5 d n L * (tower_level_definition d L + 1) ^ (d + 1) *
      main_product d n s (L + step_increment_witt_vector_valuation_filtration_3 d)

def max_exponent (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ iterated_growth_function_algebraic_height_bounds_5 d n L) (max_exponent d n s (L + step_increment_witt_vector_valuation_filtration_3 d))

def lattice_monotone : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : system_data σ r) (g g' : ℕ), g ≤ g' → 𝓛.size_bound_class g →
  𝓛.size_bound_class g'

def trivial_lattice_base_case : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : system_data (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.size_bound_class 0 ∧ conductor_sum c = 1 ∧ ∀ a, full_solution_conditions 𝓛 c a

def tower_self_le_proposition : Prop := ∀ d b : ℕ, b ≤ step_three d 3 b

def tower_monotone_witt_vector_valuation_filtration_3 : Prop := ∀ d b b' : ℕ, b ≤ b' → step_three d 3 b ≤ step_three d 3 b'

def tower_growth_bound_witt_vector_valuation_filtration_3 : Prop := ∀ d L : ℕ, (tower_level_definition d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d)

def flat_witt_coefficient_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.size_bound_class (2 ^ 2 ^ L) → full_solution_conditions 𝓛 c (charpoly_coeff_vector k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  (2 ^ 2 ^ iterated_growth_function_algebraic_height_bounds_5 d n L : ℕ) * (conductor_sum c + height_bound_threshold (2 ^ iterated_growth_function_algebraic_height_bounds_5 d n L) k) ≤
    ht x₀ →
  ∃ (witness_and_props : system_data (Fin d) 0) (c' : witness_and_props.γ → k), witness_and_props.s = s ∧ witness_and_props.size_bound_class (2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d)) ∧
    full_solution_conditions witness_and_props c' (charpoly_coeff_vector k d x₀) ∧ conductor_sum c' ≤ ((tower_level_definition d L + 1) ^ (d + 1) : ℕ) *
      conductor_sum c

def contradiction_statement_witt_vector_valuation_filtration_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.size_bound_class (2 ^ 2 ^ L) → full_solution_conditions 𝓛 c (charpoly_coeff_vector k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  (main_product d n s L : ℝ) * (conductor_sum c + height_bound_threshold (max_exponent d n s L) k) ≤ ht x₀ → False

def height_lower_bound_witt_vector_valuation_filtration_3_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ ∧ Y < ht x₀

def witness_condition_proposition : Prop := ∀ r n : ℕ,
  height_bound_with_error_term_witt_vector_valuation_filtration_3 r n (2 * main_product r n r (r + n + 2)) (max_exponent r n r (r + n + 2))

def product_upper_bound_witt_vector_valuation_filtration_3 : Prop := ∀ d n s L : ℕ,
  main_product d n s L ≤ 2 ^ 2 ^ (iterated_growth_function_algebraic_height_bounds_5 d n (L + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d) + s + 2)

def iterated_growth_monotone : Prop := ∀ d n s L : ℕ, max_exponent d n s L ≤ 2 ^ iterated_growth_function_algebraic_height_bounds_5 d n (L + s *
  step_increment_witt_vector_valuation_filtration_3 d)

def factorial_power_bound_proposition : Prop := ∀ d n : ℕ, 1 ≤ d →
  iterated_growth_function_algebraic_height_bounds_5 d n (d + n + 2 + (d + 1) * step_increment_witt_vector_valuation_filtration_3 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def implies_witt_vector_valuation_filtration_3_2 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → tower_self_le_proposition
def implies_witt_vector_valuation_filtration_3_3 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → tower_monotone_witt_vector_valuation_filtration_3
def implies_witt_vector_valuation_filtration_3_4 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → tower_growth_bound_witt_vector_valuation_filtration_3
def height_power_bounds : Prop := degree_function_properties → iterative_reduction_property → tower_growth_bounds → tower_self_le_proposition → tower_growth_bound_witt_vector_valuation_filtration_3 →
  lattice_monotone → flat_witt_coefficient_bounds
def chain_implies_contradiction : Prop := degree_function_properties → tower_self_le_proposition → flat_witt_coefficient_bounds → (∀ d, height_sum_bound_field_jacobian_criterion_main_2 d (step_three d 3)) →
  height_bound_algebraic_evaluation → contradiction_statement_witt_vector_valuation_filtration_3
def chain_implies_witness_condition : Prop := degree_function_properties → trivial_lattice_base_case → lattice_monotone → height_lower_bound_witt_vector_valuation_filtration_3_3 →
  contradiction_statement_witt_vector_valuation_filtration_3 →
  witness_condition_proposition
def chain_implies_product_upper_bound : Prop := tower_monotone_witt_vector_valuation_filtration_3 → tower_growth_bound_witt_vector_valuation_filtration_3 → product_upper_bound_witt_vector_valuation_filtration_3
def chain_implies_height_bound_explicit_constants : Prop := degree_function_properties → witness_condition_proposition → product_upper_bound_witt_vector_valuation_filtration_3 → iterated_growth_monotone →
  factorial_power_bound_proposition →
  height_bound_with_explicit_constants_witt_vector_valuation_filtration_3

end bounded_height_framework_2.witt_vector_valuation_filtration
