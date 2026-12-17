module
public import Proofs.height_data_rules
public import Proofs.weighted_poly_approximation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

abbrev uniform_degree_two : Fin 2 → ℕ := fun _ => 2

def pair_to_real_vector (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def eval_poly_as_witt_vector (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two) :=
  aeval (teichm_ller_lift p uniform_degree_two (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) Φ

def witt_vector_diophantine_approximation_statement : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), matrix_step_function_data_structure a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ negation_vector D ≤ 8 * δ * (Real.log (max 1 (continuity_law_structure Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (pair_to_real_vector a b) e ∧
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (pair_to_real_vector a b) (e + pair_to_real_vector a b i * K - δ * ν)) ∧
      map_stab p uniform_degree_two (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (eval_poly_as_witt_vector p Φ).coeff 0 ^ (p * (ν - j)) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j * A j

end bounded_height_framework.diophantine_approximation_bounds_2
