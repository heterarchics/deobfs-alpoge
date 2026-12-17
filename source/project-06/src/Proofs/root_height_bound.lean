import Proofs.bivariate_irreducibility_height

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField MvPolynomial Module height_bound_transcendence IsDedekindDomain

def number_field_height_complexity (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def root_height_bound_statement : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    diophantine_approximation_height_bounds.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + number_field_height_complexity K)

def height_bound_siegel_lemma : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → irreducible_poly_transcendental_condition (map i G) g n → 2 < 2 * g + n →
    (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      diophantine_approximation_height_bounds.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + number_field_height_complexity K)

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
