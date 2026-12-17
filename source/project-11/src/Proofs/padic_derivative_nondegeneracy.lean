import Proofs.padic_lattice_approximation
import Proofs.hilbert_nullstellensatz_heights

section

noncomputable section
namespace bounded_height_framework.V.padic_derivative_nondegeneracy
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

def edge_point {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * aeval e (pderiv i f)

def padic_derivative_bound {σ : Type} [Fintype σ] (M : ℕ) (e v : σ → ℚ) (f : MvPolynomial σ ℤ) : Prop := ∀ q : ℕ, q.Prime →
  padicNorm q (edge_point e v f) ≤ padicNorm q (aeval e f) * if q ∣ M ∨ padicNorm q (aeval e f) = 1 then 1 else q

def nondegenerate_direction_condition {σ : Type} [Fintype σ] (g M : ℕ) (e : σ → ℚ) : Prop := ∀ v : σ → ℚ,
  (∀ f, main_estimates_and_descent g f → g * |edge_point e v f| ≤ |aeval e f| ∧ padic_derivative_bound M e v f) → v = 0

variable (G : ℕ → ℕ)

def vandermonde_nondegeneracy_statement : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ), n ≤ g → multivariate_polynomial_homogeneous.valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z →
  nondegenerate_direction_condition (G g) (m * (G g).factorial) fun i : Fin (minpoly ℚ (z 0)).natDegree => (minpoly ℚ (z 0)).coeff i

def minpoly_coefficient_bounds : Prop := ∀ (n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (L : ℝ) (z : Fin (n + 1) → ℂ), 0 ≤ L →
  multivariate_polynomial_homogeneous.valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z → ‖z‖ ≤ Real.exp L → (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
    ∀ i, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = a ∧ |(a : ℝ)| ≤ Real.exp ((n + 1) * (L + 1))

end bounded_height_framework.V.padic_derivative_nondegeneracy
