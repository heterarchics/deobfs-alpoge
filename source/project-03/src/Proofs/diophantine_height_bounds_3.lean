import Proofs.smooth_homogeneous_poly
import Proofs.height_bound_transcendence

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_4
open NumberField Polynomial D

def galois_prime_series_summability : Prop := ∀ a N d : ℕ, prop_pmt_transfer_estimate a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def height_bound_squarefree_roots : Prop := ∀ N m d : ℕ, degree_relation_condition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      diophantine_approximation_height_bounds.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + height_of_univariate_polynomial f + Real.log |(discr F : ℝ)|)

def height_bound_multivariate_ratio_statement : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, bezout_condition N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      diophantine_approximation_height_bounds.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + height_of_mv_polynomial G + Real.log |(discr F : ℝ)|)

def integral_data : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    height_bound_transcendence.good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      diophantine_approximation_height_bounds.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end bounded_height_framework.diophantine_height_bounds_4
