import Proofs.empty_module_15
import Proofs.tower_pow_iteration
import Proofs.diophantine_lower_bound
import Proofs.canonical_height_annihilator
import Proofs.special_prime_polynomials
import Proofs.empty_module_3
import Proofs.transcendence_degree_ideal
import Proofs.derivation_quotient_integral
import Proofs.aeval_shift_derivatives
import Proofs.finite_place_norm_bounds
import Proofs.periodic_orbit_invariance
import Proofs.homogeneous_valuation_bounds
import Proofs.injective_polynomial_tuple
import Proofs.torsion_height_bounds_4
import Proofs.uniform_fiber_transfer
import Proofs.vanishing_factorization
import Proofs.differential_order_condition
import Proofs.normalized_log_height
import Proofs.integral_element_valuation
import Proofs.subring_power_series
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.B
open MvPolynomial IntermediateField Module reduction_valuation_roth E291425 height_chain_conjectures canonical_height_and_annihilator_conjectures.growth_param_conditions bounded_polynomial_systems.algebraic_independence_bounding bounded_polynomial_systems.option_elimination_reduction Height
open Fintype (card)
noncomputable section

def multivariate_polynomial_vanishing_condition : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, main_estimates_and_descent g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), fiber_nonempty_noether_lemma_and_nullstellensatz Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ main_estimates_and_descent (aux_bound_exp M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), fiber_nonempty_noether_lemma_and_nullstellensatz Y c → aeval c μ = 0
def single_element_polynomial_approximation_polynomial_vanishing_height_bounds : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ bounded_algebraic_dependence k t → bounded_dependence_with_constant k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, main_estimates_and_descent (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def bounded_degree_polynomial_cardinality : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | main_estimates_and_descent e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def good_tuple_structure_truncated_gauge_approximation {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, bounded_dependence_with_constant g y (w l)
def height_amplification_under_independence : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  good_tuple_structure_truncated_gauge_approximation g y w → bounded_rational_expression g w a → bounded_dependence_with_constant (T 8 g) y a
def nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_2 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), good_tuple_structure_truncated_gauge_approximation g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, main_estimates_and_descent (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end hilbert_function_degree_bounds.B
