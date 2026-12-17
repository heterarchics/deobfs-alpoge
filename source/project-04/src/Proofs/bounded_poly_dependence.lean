module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_polynomial_systems.algebraic_independence_bounding
open MvPolynomial

def main_estimates_and_descent (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def bounded_univariate_poly_of_mv (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, main_estimates_and_descent g (q.coeff k)

def bounded_algebraic_dependence (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ main_estimates_and_descent e H ∧ aeval t H = 0

def bounded_dependence_with_constant (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  bounded_algebraic_dependence g fun o : Option τ => o.elim x y

def bounded_rational_expression (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, main_estimates_and_descent g a ∧ main_estimates_and_descent g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def bounded_poly_closure_properties : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → main_estimates_and_descent g P → main_estimates_and_descent g' P) ∧ main_estimates_and_descent g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → main_estimates_and_descent g (C m : MvPolynomial σ ℤ)) ∧ (main_estimates_and_descent g P → main_estimates_and_descent g (-P)) ∧
  (main_estimates_and_descent g P → main_estimates_and_descent g Q → main_estimates_and_descent (g + 1) (P + Q)) ∧ (main_estimates_and_descent g P → main_estimates_and_descent g' Q → main_estimates_and_descent (g + g') (P * Q)) ∧
  (main_estimates_and_descent g P → ∀ k, main_estimates_and_descent (k * g) (P ^ k)) ∧ (main_estimates_and_descent g P → ∀ i, main_estimates_and_descent (2 * g) (pderiv i P)) ∧
  (main_estimates_and_descent g P → ∀ f : σ → τ, main_estimates_and_descent g (rename f P)) ∧ (main_estimates_and_descent g P → P.support.card ≤ 2 ^ g) ∧
  (main_estimates_and_descent g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, main_estimates_and_descent g' (f i)) → main_estimates_and_descent (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, main_estimates_and_descent g (f i)) →
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) ∧ main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, main_estimates_and_descent g (M i j)) →
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, main_estimates_and_descent g R → ∀ a, main_estimates_and_descent g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, main_estimates_and_descent g R → bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) → main_estimates_and_descent (2 * g + 1) R

end bounded_polynomial_systems.algebraic_independence_bounding
