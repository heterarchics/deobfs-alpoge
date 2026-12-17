import Proofs.minkowski_approximation
import Proofs.main_result_estimates

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped NNReal BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField bounded_height_framework.E bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_data)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def sieve_decomposition_statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → probabilistic_independence_bounds.hi_embedding η l ≤ probabilistic_independence_bounds.lo η l') → 7 ≤ p →
    ∃ 𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, (𝒥.variance_and_distance_property ∧ good_covering_condition_algebraic_number_theory_minkowski 𝒥) ∧ ∀ l : Λ, ∃ S : probabilistic_independence_bounds.dense_embedding_data W n l η,
      E.lattice_approximation_construction.lifted_structure_exists S ∧ ∀ (j : Fin n) E, uniform_random_variable E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.map_2 (S.T.G (j + 1) E)

def structured_set_existence_statement : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : chain_threshold_structure d n, large_params_struct S (E.main_result_estimates.exponent_bound_formula_main_result_estimates n) J t ∧ growth_param_conditions n (E.main_result_estimates.exponent_bound_formula_main_result_estimates n) (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, morphism_family_type (p := P) (A.res P) n, ∀ P ∈ S.W, full_conditions_bundle (S.ζ' P) (ξ P) S.κ' S.lam

def sieve_implies_structured_set : Prop := sieve_decomposition_statement → structured_set_existence_statement

end bounded_height_framework.algebraic_number_theory_minkowski
