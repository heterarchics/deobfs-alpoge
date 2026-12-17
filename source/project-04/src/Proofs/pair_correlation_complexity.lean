import Proofs.volume_counting_bound
import Proofs.tower_exp_approximation
import Proofs.transference_equidistribution

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)

def correlation_bound_statement {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : ultrafilter_limit_structure_reduction_valuation_roth) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
    (E : G.dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) → probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
      module_map_teichmuller.unitary_approximation_setup.expression_node_count x + module_map_teichmuller.unitary_approximation_setup.expression_node_count x' ≤ k →
      |valued_lattice.rel (G.eval_mod_p s ζ E σ y x) (G.eval_mod_p s ζ E σ y x') - G.rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y x x'| ≤
        1 / k * G.rel_distance_mod_p_transference_main_2 s ζ E σ

def main_proposition_statement : Prop := G.transference_struct → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → pair_correlation_bound dep C 1 → ε ≤ 1 → 100 * ((count_in_set dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : module_map_teichmuller.unitary_approximation_setup.sieve_parameter_conditions, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.valid_encoding_structure_conditional_midpoint_protocol (module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N)) →
  correlation_bound_statement dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def epsilon_bound_property : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ max_bound_times_six b ∧ max_bound_times_six b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < epsilon_bound_pair_correlation_complexity b k ∧ epsilon_bound_pair_correlation_complexity b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * epsilon_bound_pair_correlation_complexity b k ≤ 1 ∧
    max_bound_times_six b * k * epsilon_bound_pair_correlation_complexity b k ≤ 1 / k

def quantity_comparison_property : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ sigma_bound b n (epsilon_bound_pair_correlation_complexity b k) ∧
  1 ≤ (complexity_bound_pair_correlation_complexity b n k : ℝ) * (epsilon_bound_pair_correlation_complexity b k / sigma_bound b n (epsilon_bound_pair_correlation_complexity b k)) ∧
  sigma_bound b n (epsilon_bound_pair_correlation_complexity b k) ≤ complexity_bound_pair_correlation_complexity b n k ∧
  1 ≤ (complexity_bound_pair_correlation_complexity b n k : ℝ) * (scaled_product_pair_correlation_complexity b n (epsilon_bound_pair_correlation_complexity b k) / 2) ∧
  max (epsilon_factor b n (epsilon_bound_pair_correlation_complexity b k)) (norm_bound_pair_correlation_complexity b n (epsilon_bound_pair_correlation_complexity b k)) ≤ complexity_bound_pair_correlation_complexity b n k
def epsilon_implies_comparison : Prop := epsilon_bound_property → quantity_comparison_property

def monotonicity_of_pair_correlation_complexity : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → complexity_bound_pair_correlation_complexity b n k ≤ complexity_bound_pair_correlation_complexity b' n' k'
def computability_of_diagonal_complexity : Prop := Computable diagonal_complexity

end bounded_height_framework.E.pair_correlation_complexity
