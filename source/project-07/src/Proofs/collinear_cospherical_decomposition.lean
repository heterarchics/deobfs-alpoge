module
public import Proofs.witt_kahler_derivation
public import Proofs.rational_points_bound
public import Proofs.house_bound_height_spectrum

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.collinear_cospherical_decomposition
open NumberField IsDedekindDomain Module Real diophantine_approximation_height_bounds IntermediateField
open valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.mordell_heights_and_laurent_derivatives

def erdos_type_decomposition_conjecture : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def bounded_no_collinear_cospherical_conjecture : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def main_theorem : Prop := auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c → bounded_rational_points_squarefree → bounded_valuation_count_by_degree → erdos_type_decomposition_conjecture ∧ bounded_no_collinear_cospherical_conjecture

section Defs
variable {K : Type} [Field K] [NumberField K]

def is_square_conjugate_pair (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def bounded_quadratic_roots (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def row_update_pair (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def top_val {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : unit_valuation_at_e e v ∧ unit_valuation_at_e e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def defect_at_b {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := normalized_log_height_height_bounds_special_sets (inverse_differences e x) -
  top_val e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def exact_distance_height {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  top_val e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def quadratic_field_bounded_set_finite : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → S.encard ≤ N

def mobius_height_control : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (row_update_pair a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (row_update_pair a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      row_update_pair (row_update_pair a b c a') (row_update_pair a b c b') (row_update_pair a b c c') (row_update_pair a b c z) = row_update_pair a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → is_square_conjugate_pair σ S → is_square_conjugate_pair σ (row_update_pair a b c '' (S \ {c}))) ∧
    ∀ B, bounded_quadratic_roots σ S B → bounded_quadratic_roots σ (row_update_pair a b c '' (S \ {c})) B

def auxiliary_polynomial_height_bound_collinear_cospherical_decomposition : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def polynomial_nonvanishing_height : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      exact_distance_height e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def mobius_height_inequality : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  distinct_nonzero_tuple e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (row_update_pair (e a) (e b) (e c) x) ≤ defect_at_b e e' x + 3 * exact_distance_height e e' x / M + log 2

def approximation_by_height : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → distinct_nonzero_tuple e → distinct_nonzero_tuple e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      defect_at_b e e' x ≤ η * (ht x + sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e' + log |(discr K : ℝ)|) + C

def polynomial_vanishing_on_large_set : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ row_update_pair a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def hensel_lift_power_series_collinear_cospherical_decomposition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), entropy_axioms_full G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def transcendental_valuation_bound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ kaehler_differential_rank k K

def bounded_invariant_for_square_roots : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    entropy_axioms_full G t y → bounded_bivariate_polynomial G n → bounded_bivariate_polynomial φ n → transcendental_extension_with_trivial_residues_heights_valuations_kahler k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → kaehler_differential_rank k E ≤ c

def bounded_solutions_irreducible_bivariate_poly : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → bounded_bivariate_polynomial G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def removing_collinear_cospherical_subset : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def problem_implication : Prop := height_lower_bound_via_inverse_differences → mobius_height_inequality
def problem_implication_2 : Prop := auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c → bounded_special_count_by_complexity → approximation_by_height
def problem_implication_3 : Prop := mobius_height_control → auxiliary_polynomial_height_bound_collinear_cospherical_decomposition → polynomial_nonvanishing_height → mobius_height_inequality → approximation_by_height →
  bounded_height_framework.cross_ratio_and_torsion_bounds.homogeneous_polynomials → bounded_height_framework.cross_ratio_and_torsion_bounds.bounded_log_height_finite → polynomial_vanishing_on_large_set
def problem_implication_4 : Prop := integral_basis_existence_heights_valuations_kahler_3 → kaehler_trace_equivalence_heights_valuations_kahler → basis_properties_conjecture → transcendental_valuation_bound
def kaehler_trace_implies_bounded_invariant : Prop := kaehler_trace_equivalence_heights_valuations_kahler → bounded_invariant_for_square_roots
def problem_implication_6 : Prop := hensel_lift_power_series_collinear_cospherical_decomposition → transcendental_valuation_bound → bounded_invariant_for_square_roots → bounded_valuation_count_by_degree → bounded_solutions_irreducible_bivariate_poly
def problem_implication_7 : Prop := mobius_height_control → polynomial_vanishing_on_large_set → bounded_solutions_irreducible_bivariate_poly → quadratic_field_bounded_set_finite
def problem_implication_8 : Prop := bounded_rational_points_squarefree → removing_collinear_cospherical_subset
def problem_implication_9 : Prop := sqrt_k_decomposition_exists_valuation_height_bounds_5_2 → number_field_sqrt_k_embedding → quadratic_field_bounded_set_finite → removing_collinear_cospherical_subset → erdos_type_decomposition_conjecture
def erdos_decomposition_implies_bounded_no_collinear : Prop := erdos_type_decomposition_conjecture → bounded_no_collinear_cospherical_conjecture

end valuation_height_bounds_4.collinear_cospherical_decomposition
