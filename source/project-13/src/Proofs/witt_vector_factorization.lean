import Proofs.bivariate_height_index

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

def bivariate_to_univariate {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def homogeneous_witt_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (eval_two_var_poly G 0 1) →
    ∀ (h_delta_2 : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u w : Polynomial (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
        IsUnit h_delta_2 →
      u * bivariate_to_univariate G + w * Polynomial.derivative (bivariate_to_univariate G) = Polynomial.C h_delta_2 →
      ∃ θ : Fin q → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (eval_two_var_poly G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end bounded_height_framework.height_bound_framework
