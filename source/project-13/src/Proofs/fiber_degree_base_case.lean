import Proofs.conjecture_encoding_bound

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def indicator_pair_def {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def frobenius_teichmuller_torsion_free : Prop := p_adic_separation_and_convergence → full_conditions_bundle.witt_ideal_teichmuller_lift →
  xi_predicate_quantifier fun {p} _ _ {_} {n} ζ ξ κ => approximation_existence_algebraic_number_theory_minkowski ξ → good_morphism_structure ζ ξ κ → frobenius_convergence_condition ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
      ∃ c, single_swap_fiber_bound_structure ξ κ Z (1 : Matrix A A (witt_vector_over_Zp p)) α γ (indicator_pair_def α γ j) F c

def witt_vector_approximation : Prop := p_adic_separation_and_convergence →
  xi_predicate_quantifier fun {p} _ _ {_} {n} ζ ξ κ => approximation_existence_algebraic_number_theory_minkowski ξ → good_morphism_structure ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
      ∃ c, single_swap_fiber_bound_structure ξ κ Z (1 : Matrix A A (witt_vector_over_Zp p)) α γ (indicator_pair_def α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ) (j : Fin n) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ →
      uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ (indicator_pair_def α γ j) F c

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
