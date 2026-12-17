import Proofs.empty_module_15
import Proofs.shift_invariant_ackermann
import Proofs.iterate_monotone_bounds
import Proofs.hasse_derivative_framework
import Proofs.empty_module_3
import Proofs.transcendence_degree_ideal
import Proofs.derivation_quotient_integral
import Proofs.aeval_shift_derivatives
import Proofs.finite_place_norm_bounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace effective_complexity_bounds

def monomial_product_eval_multilinear_expansion_and_weighted_bounds {σ : Type} (g : ℕ) (P : MvPolynomial σ dual_algebraic_closure_Q) : Prop := P.totalDegree ≤ g ∧ ∀ m, dimension_parameters g (P.coeff m)
def ideal_generated_by_bounded_degree_elements_effective_complexity_bounds {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) : Prop := I = Ideal.span {P ∈ I | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P}
def ideal_generated_by_total_degree_bounded_elements {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def exists_nonzero_poly_vanishing_at_point {Ω τ : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) dual_algebraic_closure_Q, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Field K'] [Algebra dual_algebraic_closure_Q K'] (g : ℕ)
def bounded_degree_ideal_with_card_condition [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g (witt_ideal dual_algebraic_closure_Q a)
def exists_bounded_degree_ratio_representation (w : σ → K) (a : K) : Prop := ∃ p q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g p ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def cost_structure (z : σ → K) (z' : σ → K') : Prop := ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → (aeval z P = 0 ↔ aeval z' P = 0)
def set_closed_under_vanishing_equivalence (S : Set (σ → K)) : Prop := ∀ z z', cost_structure g z z' → z ∈ S → z' ∈ S
def independent_over_k (p : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) (z : σ → K) : Prop := p ≤ witt_ideal dual_algebraic_closure_Q z ∧ ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → aeval z P = 0 → P ∈ p
end
def norm_tuple {ι : Type} [Fintype ι] (a : ι → dual_algebraic_closure_Q) : ℝ≥0∞ := ENNReal.ofReal (abs_log_height a)
section
end

end effective_complexity_bounds
