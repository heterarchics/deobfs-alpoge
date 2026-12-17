import Proofs.admissible_approximation_framework

namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_data)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def rule_evaluation_bound_local_field_graph_evaluation : Prop := ∀ (T : bounded_height_framework.problem_data), T.problem_valid → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ (r.K T.o).holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ expression_node_count (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ expression_node_count f.P ≤ T.k ∧
    (boolean_formula.atom (bounded_height_framework.move_type.t r.z {f.ϖ} r.θ) : boolean_formula (bounded_height_framework.move_type T.ι T.V)).holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol k')

def approximate_sum_ratio_bound : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def bounded_list_sum_range : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def error_bound_condition : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
def parameter_bound_condition : Prop := ∀ (k F m : ℕ) (A scaled_partial_sum_probabilistic_independence_bounds_2 : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → scaled_partial_sum_probabilistic_independence_bounds_2 ≤ 1 → 1 ≤ F * scaled_partial_sum_probabilistic_independence_bounds_2 →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * scaled_partial_sum_probabilistic_independence_bounds_2
def sigma_cubed_parameter_bounds : Prop := ∀ (k F m p : ℕ) (scaled_partial_sum_probabilistic_independence_bounds_2 σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * scaled_partial_sum_probabilistic_independence_bounds_2 → scaled_partial_sum_probabilistic_independence_bounds_2 ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ scaled_partial_sum_probabilistic_independence_bounds_2 * σ ∧ (scaled_partial_sum_probabilistic_independence_bounds_2 * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

end bounded_height_framework.E.local_field_graph_evaluation
