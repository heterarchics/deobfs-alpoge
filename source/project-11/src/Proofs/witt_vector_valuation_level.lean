import Proofs.witt_vector_factorization_2

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def fin_two_indicator : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def valuation_level_set_diophantine_approximation_bounds_3 (p n : ℕ) (e : ℝ) : Set (grid_index_type (const_dep_two n)) := {a | field_extension_degree p 1 a = e}

def valuation_level_set_liouville_witt_cardinality (p n : ℕ) (e ν : ℝ) : Set (grid_index_type (const_dep_two n)) := {a | field_extension_degree p 1 a = e ∧ field_extension_degree p fin_two_indicator a < ν}

def injective_automorphism_existence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)), Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ →
        σ Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) ∧
      ∀ (t : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)),
        Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0) t →
        σ Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) t

def cardinality_bound_criterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard < (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
