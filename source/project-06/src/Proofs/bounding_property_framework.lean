import Proofs.lifting_approximation_conditions
import Proofs.pair_correlation_complexity

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def single_embedding_main_theorem_framework : G.almost_commutes_with_matrix dep → G.almost_commutes_with_matrix dep → witt_vector_over_Zp p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def sub_unit_construction_main_theorem_framework (ξ : encoding_function_type W n) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n)) (z : ι → witt_vector_over_Zp p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  step_map_x ξ E (single_embedding_main_theorem_framework dep p) 1 ⟨z, finset_sum_zf (gen_set_at_j dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def generalized_bounding_property_main_theorem_framework (n k : ℕ) (s : ultrafilter_data) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.almost_commutes_with_matrix dep → A → witt_vector_over_Zp p) {V : Type}
    (y : V → ι → witt_vector_over_Zp p), full_conditions_bundle ζ ξ (σ ^ 2) l → uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ relative_ratio ξ Z w σ s ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
      expression_node_count x + expression_node_count x' ≤ k →
      |valued_lattice.rel (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relative_ratio ξ Z w σ s * normalized_eval_ratio p dep (s.N * σ) y x x'| ≤ 1 / k * relative_ratio ξ Z w σ s

def simplified_bounding_property (n k : ℕ) (s : ultrafilter_data) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → witt_vector_over_Zp p), full_conditions_bundle ζ ξ (σ ^ 2) l →
    uniform_random_variable (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ s ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
      x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → expression_node_count x + expression_node_count x' ≤ k →
      |valued_lattice.rel (eval_step_composition ξ E (single_embedding_main_theorem_framework dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (eval_step_composition ξ E (single_embedding_main_theorem_framework dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ s * normalized_eval_ratio p dep (s.N * σ) y x x'| ≤
        1 / k * relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ s
end Constants

def main_theorem_statement_general : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.pair_correlation_complexity.count_in_set dep : ℝ) + 1) * ε ≤ 1 → E.pair_correlation_complexity.max_bound_times_six (E.pair_correlation_complexity.count_in_set dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : sieve_parameter_conditions, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N)) →
  generalized_bounding_property_main_theorem_framework dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def main_theorem_statement_simplified : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.pair_correlation_complexity.count_in_set dep : ℝ) + 1) * ε ≤ 1 → E.pair_correlation_complexity.max_bound_times_six (E.pair_correlation_complexity.count_in_set dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : sieve_parameter_conditions, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N)) →
  simplified_bounding_property dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
