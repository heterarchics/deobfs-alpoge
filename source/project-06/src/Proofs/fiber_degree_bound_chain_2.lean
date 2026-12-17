import Proofs.fiber_degree_bound_chain_3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def indicator_pair_def {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def frobenius_teichmuller_torsion_free : Prop := p_adic_separation_and_convergence → full_conditions_bundle.witt_ideal_teichmuller_lift →
  zeta_xi_predicate_quantifier fun {p} _ _ {_} {n} ζ ξ κ => transport_condition ξ → encoding_properties ζ ξ κ → action_condition_algebraic_number_theory_minkowski ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
      ∃ c, single_swap_fiber_bound_structure ξ κ Z (1 : Matrix A A (witt_vector_over_Zp p)) α γ (indicator_pair_def α γ j) F c

def witt_vector_approximation_2 : Prop := p_adic_separation_and_convergence →
  zeta_xi_predicate_quantifier fun {p} _ _ {_} {n} ζ ξ κ => transport_condition ξ → encoding_properties ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
      ∃ c, single_swap_fiber_bound_structure ξ κ Z (1 : Matrix A A (witt_vector_over_Zp p)) α γ (indicator_pair_def α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ) (j : Fin n) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ →
      uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ (indicator_pair_def α γ j) F c

def general_vector_property : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
    (∀ (j : Fin n) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ (indicator_pair_def α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      interleave_condition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ e F c

def main_conclusion_prop_fiber_degree_bound_chain : Prop := frobenius_teichmuller_torsion_free → witt_vector_approximation_2 → general_vector_property → existence_property_fiber_degree_bound_chain

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
