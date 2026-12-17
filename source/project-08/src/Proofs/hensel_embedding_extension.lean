module
public import Proofs.collinear_cospherical_decomposition_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module Polynomial IntermediateField
open valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.collinear_cospherical_decomposition

def hensel_root_existence_property : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def hensel_root_implies_lift_power_series : Prop := hensel_root_existence_property → hensel_lift_power_series_collinear_cospherical_decomposition

def embedding_extension_property_quadratic_field_height_bounds : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def hensel_implies_embedding_extension : Prop := hensel_root_existence_property → embedding_extension_property_quadratic_field_height_bounds

def valuation_continuity_property : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ upper_range_set k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def existence_of_special_pair : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), entropy_axioms_full G t y

def eval_preserves_degree_and_separable {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def quadratic_bounds_and_sequence_property_preservation : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    bounded_bivariate_polynomial G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧
      (∀ y : k, {x : k | G.evalEval x y = 0}.encard ≤ n) ∧
      {x : k | ¬ eval_preserves_degree_and_separable G x}.encard ≤ (3 * n ^ 2 : ℕ)

def valuation_subring_existence_quadratic_field_height_bounds_3 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y : K) (x : k) (h : k[X]), entropy_axioms_full G t y →
      Irreducible G → 0 < h.natDegree → h ∣ G.map (evalRingHom x) →
        ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ algebraMap K E y ∈ O ∧
          O.valuation (algebraMap K E t - algebraMap k E x) < 1 ∧
          O.valuation (aeval (algebraMap K E y) h) < 1

def integral_basis_discriminant_bound : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K),
    (∀ l, IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l)) ∧
      ∃ Δ : k[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 * ∑ l, 𝓑.d l ∧ ∀ s : K,
        (∀ l, (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) ∈ Algebra.adjoin k {𝓑.t}) →
          ∃ c : Fin (𝓑.m + 1) → k[X], aeval 𝓑.t Δ * s = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l

def valuation_root_implication : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (p : k[X]),
    Transcendental k t → FiniteDimensional k⟮t⟯ K →
      (∀ s : K, (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
          (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) →
        IsIntegral (Algebra.adjoin k {t}) (aeval t p * s)) →
      ∀ (c : k) (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) →
        O.valuation y < 1 → O.valuation (t - algebraMap k K c) < O.valuation y → p.eval c = 0

def main_implication_chain_one_quadratic_field_height_bounds : Prop :=
  basis_with_valuation_existence → basis_properties_conjecture → integral_basis_discriminant_bound → valuation_root_implication → transcendental_valuation_bound

def kaehler_differential_surjectivity : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K), Transcendental k t →
    FiniteDimensional k⟮t⟯ K → Function.Surjective fun s : K => s • KaehlerDifferential.D k K t

def integral_degree_bound_quadratic_field_height_bounds : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (ι : Type) [Fintype ι]
    (b : ι → K) (N : ℕ), Transcendental k t → Submodule.span k⟮t⟯ (Set.range b) = ⊤ →
      (∀ i, IsIntegral (Algebra.adjoin k {t}) (b i)) →
      (∀ i, IsIntegral (Algebra.adjoin k {t⁻¹}) (b i / t ^ N)) → complexity_degree k K ≤ Fintype.card ι * N

def main_implication_chain_two_quadratic_field_height_bounds : Prop := kaehler_trace_equivalence_heights_valuations_kahler → kaehler_differential_surjectivity → integral_degree_bound_quadratic_field_height_bounds

def eval_poly_at_pair {k K : Type} [Field k] [Field K] [Algebra k K] (φ : k[X][X]) (t y : K) : K :=
  φ.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y

def span_and_transcendence_from_special_pair_quadratic_field_height_bounds_3 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y f : K) (r : E) (n : ℕ), entropy_axioms_full G t y →
      G.natDegree ≤ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
        Transcendental k (algebraMap K E t) ∧
          Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
            algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ)) = ⊤

def integrality_of_scaled_powers : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (G φ : k[X][X]) (t y r : E) (n i j : ℕ),
    t ≠ 0 → G ≠ 0 → bounded_bivariate_polynomial G n → bounded_bivariate_polynomial φ n → eval_poly_at_pair G t y = 0 → r ^ 2 = eval_poly_at_pair φ t y →
      i < n → j < 2 →
        IsIntegral (Algebra.adjoin k {t})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j) ∧
          IsIntegral (Algebra.adjoin k {t⁻¹})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j /
              t ^ (2 * n ^ 2))

def transcendence_degree_cubic_bound : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G φ : k[X][X]) (t y : K) (r : E), entropy_axioms_full G t y →
      bounded_bivariate_polynomial G n → bounded_bivariate_polynomial φ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E (eval_poly_at_pair φ t y) →
        complexity_degree k E ≤ 4 * n ^ 3

def main_implication_chain_three_quadratic_field_height_bounds : Prop := span_and_transcendence_from_special_pair_quadratic_field_height_bounds_3 → integrality_of_scaled_powers → integral_degree_bound_quadratic_field_height_bounds → transcendence_degree_cubic_bound

def distinct_fiber_points {k : Type} [Field k] {b : ℕ} (G : k[X][X]) (p : Fin b → k × k) : Prop :=
  (∀ i, G.evalEval (p i).1 (p i).2 = 0 ∧ eval_preserves_degree_and_separable G (p i).1) ∧
    ∀ i j, i ≠ j → G.evalEval (p i).1 (p j).2 ≠ 0

def main_prop_quadratic_field_height_bounds : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G : k[X][X]) (t y : K) (r : E)
    (p : Fin (4 * n + 1) → k × k), entropy_axioms_full G t y → Irreducible G → 2 ≤ G.natDegree →
      G.natDegree ≤ n → distinct_fiber_points G p → transcendental_extension_with_trivial_residues_heights_valuations_kahler k E → K⟮r⟯ = ⊤ →
        r ^ 2 = algebraMap K E
          (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)) → 2 ≤ complexity_degree k E

def main_prop_implication : Prop := span_and_transcendence_from_special_pair_quadratic_field_height_bounds_3 → valuation_subring_existence_quadratic_field_height_bounds_3 → transcendental_valuation_bound → main_prop_quadratic_field_height_bounds

def encard_bound_for_number_field_extension (c d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ complexity_degree F K → complexity_degree F K ≤ c → (upper_range_set F K).encard ≤ U

def encard_bound_for_nonsingular_zeros (n d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (p : Fin (4 * n + 1) → F × F),
    finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → bounded_bivariate_polynomial G n → distinct_fiber_points G p →
      {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U

def main_implication_chain_quadratic_field_height_bounds_3 : Prop :=
  existence_of_special_pair → hensel_lift_power_series_collinear_cospherical_decomposition → embedding_extension_property_quadratic_field_height_bounds → valuation_continuity_property → span_and_transcendence_from_special_pair_quadratic_field_height_bounds_3 → main_prop_quadratic_field_height_bounds →
    transcendence_degree_cubic_bound → ∀ n d U : ℕ, encard_bound_for_number_field_extension (4 * (4 * n + 1) ^ 3) d U →
      encard_bound_for_nonsingular_zeros n d U

def square_product_set_bound (n d N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (T : Set (F × F)), finrank ℚ F = d →
    Irreducible G → 2 ≤ G.natDegree → bounded_bivariate_polynomial G n → (∀ p ∈ T, G.evalEval p.1 p.2 = 0) →
      (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def explicit_bound_formula_quadratic_field_height_bounds (n U : ℕ) : ℕ := 3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) + U

def square_distance_bound_implication : Prop :=
  quadratic_bounds_and_sequence_property_preservation → ∀ n d U : ℕ, encard_bound_for_nonsingular_zeros n d U → square_product_set_bound n d (explicit_bound_formula_quadratic_field_height_bounds n U)

end valuation_height_bounds_4.quadratic_field_height_bounds
