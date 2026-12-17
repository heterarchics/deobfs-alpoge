module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def tower_exponent_bound_valuation_height_bounds_5_2 : ℕ := 2 ^ 2 ^ 2170

def height_log_bound_statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    tower_exponent_bound_valuation_height_bounds_5_2 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ galois_equivariant_torsion_embedding W p →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 47 / 48 * ht (j_invariant_variant W) + log p ^ 4

def prime_polynomial_bound_statement (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W →
    p.Prime → ¬ galois_equivariant_torsion_embedding W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (j_invariant_variant W)) ^ γ

def explicit_prime_bound_statement : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), prime_polynomial_bound_statement c γ → extended_graph_type d (1 / 100) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → cm_by_integer_multiplication W → p.Prime → ¬ galois_equivariant_torsion_embedding W p →
        (p : ℝ) ≤ tower_exponent_bound_valuation_height_bounds_5_2 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def main_implication_statement_valuation_height_bounds_5 : Prop := height_log_bound_statement → explicit_prime_bound_statement

def galois_image_classification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), 5 ≤ p → ¬ p ∣ Nat.card G →
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p))

noncomputable def modified_c4_invariant {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)) ^ 3 * division_polynomial_product W p T / W.Δ

def modified_c4_height_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ht (modified_c4_invariant W p T) ≤ ht (j_invariant_variant W) + 100 * log p

def modular_equation_condition {K : Type} [Field K] (j₀ u : K) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ coeff 1 φ = u ∧ ∀ x y : K⟦X⟧, x = C j₀ + X → y = C j₀ + φ →
    (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

def integer_polynomial_approximation_valuation_height_bounds_5 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ P : ℕ → Polynomial ℤ, (∀ n, (P n).natDegree ≤ n ∧
    ∀ i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 → (modular_equation_condition (j₀ : K) u φ ↔
      ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))

def cm_point_condition {K : Type} [Field K] (p : ℕ) (j₀ : ℤ) (u : K) : Prop :=
  ∃ (a b : ℤ) (θ : K), (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ u * p ^ 2 = (a + b * θ) ^ 4) ∨
    (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ u * p ^ 3 = (a + b * θ) ^ 6)

def nonvanishing_over_complex : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ) (φ : ℂ⟦X⟧) (A : MvPolynomial (Fin 2) ℂ), p.Prime → 5 ≤ p →
    cm_point_condition p j₀ u → modular_equation_condition (j₀ : ℂ) u φ → A ≠ 0 → A.degreeOf 1 ≤ p →
      MvPolynomial.aeval ![C (j₀ : ℂ) + X, C (j₀ : ℂ) + φ] A ≠ 0

def vanishing_implies_zero_valuation_height_bounds_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) (δ : ℕ),
    j₀ = 0 ∨ j₀ = 1728 → u ≠ 0 → modular_equation_condition (j₀ : K) u φ → Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
    (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A →
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A = 0

def galois_fixed_valuation {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

def specialization_data_valuation_height_bounds_5 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F)
    (p : ℕ) (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.valuation L (6 * p : L) = 1 ∧ w.valuation L (algebraMap F L (W.c₄ ^ 3 / W.Δ)) ≤ 1 ∧
    ∃ σ : L ≃ₐ[F] L, galois_fixed_valuation w σ ∧
      Affine.Point.map (W' := W) (σ : L →ₐ[F] L) T ∈ AddSubgroup.zmultiples T ∧
      ∃ S : (W.baseChange L).toAffine.Point, p • S = 0 ∧
        (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep

def p_adic_approximation_statement_valuation_height_bounds_5 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 → p.Prime →
    5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → specialization_data_valuation_height_bounds_5 W p T w →
      ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : L) u φ ∧
        w.valuation L (j_invariant_variant (W.baseChange L) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (modified_c4_invariant (W.baseChange L) p T - j₀ -
            (trunc μ φ).eval (j_invariant_variant (W.baseChange L) - j₀)) ≤
              w.valuation L (j_invariant_variant (W.baseChange L) - j₀) ^ μ

def torsion_point_height_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))), W.Δ ≠ 0 → p.Prime → security_parameter_bound ≤ p →
    addOrderOf T = p → (∀ w ∈ S, specialization_data_valuation_height_bounds_5 W p T w) → ht (j_invariant_variant W) ≤ log p ^ 3 ∨
      (∑ w ∈ S, (local_deficiency w (algebraMap F L (j_invariant_variant W * (j_invariant_variant W - 1728))) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (j_invariant_variant W) / 5000 + log p ^ 3

def main_hypotheses_implication_valuation_height_bounds_5 : Prop :=
  modified_c4_height_bound → integer_polynomial_approximation_valuation_height_bounds_5 → nonvanishing_over_complex → vanishing_implies_zero_valuation_height_bounds_5 → p_adic_approximation_statement_valuation_height_bounds_5 → torsion_point_height_bound_valuation_height_bounds_5_2

def galois_conjugation_torsion : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (W : WeierstrassCurve F) (p e : ℕ) (S : (W.baseChange L).toAffine.Point)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    e = 2 ∨ e = 3 → addOrderOf S = p → w.asIdeal.LiesOver v.asIdeal → v.valuation F (6 * p : F) = 1 →
    0 ≤ local_deficiency v (j_invariant_variant W) → ¬ (e : ℤ) ∣ local_deficiency v W.Δ → ∃ σ : L ≃ₐ[F] L, galois_fixed_valuation w σ ∧
      (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep ∧
      ∀ R : (W.baseChange L).toAffine.Point, p • R = 0 →
        (Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) R).xRep = R.xRep

noncomputable def restricted_prime_sum_height {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p e : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧
    ¬ (e : ℤ) ∣ local_deficiency v W.Δ), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def number_field_height_valuation_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → W.c₄ ≠ 0 →
    W.c₆ ≠ 0 → p.Prime → 5 ≤ p →
      normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 5 / 6 * ht (j_invariant_variant W) + j_point_height (j_invariant_variant W) + restricted_prime_sum_height W p 2 +
        restricted_prime_sum_height W p 3 + 20 * log p ∧
      (cyclotomic_height_condition W p 2 → normalized_varying_places_height (j_invariant_variant W / 1728) ≤
        23 / 24 * ht (j_invariant_variant W) + j_point_height (j_invariant_variant W) + 40 * log p) ∧
      (cyclotomic_height_condition W p 10 → normalized_varying_places_height (j_invariant_variant W / 1728) ≤
        23 / 24 * ht (j_invariant_variant W) + j_point_height (j_invariant_variant W) + restricted_prime_sum_height W p 3 + 40 * log p)

def two_torsion_galois_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_points_algebraic_closure W),
    W.Δ ≠ 0 → p.Prime → security_parameter_bound ≤ p → 2 * finrank ℚ F + 1 < p → (∀ i, addOrderOf (T i) = p) →
    T 1 ∉ AddSubgroup.zmultiples (T 0) →
    (∀ σ i, ∃ j, galois_action_on_weierstrass_points W σ (T i) ∈ AddSubgroup.zmultiples (T j)) →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ cyclotomic_height_condition W p (if p % 3 = 2 then 2 else 10)

def modular_representation_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (G : Subgroup (GL (Fin 2) (ZMod p))), W.Δ ≠ 0 →
    tower_exponent_bound_valuation_height_bounds_5_2 ≤ p → 120 * finrank ℚ F + 1 < p → full_p_torsion_embedding W p e →
    (∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v)) →
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) →
    (∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))) →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ cyclotomic_height_condition W p (if p % 3 = 2 then 2 else 10)

def main_theorem_conditional_valuation_height_bounds_5 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full → galois_image_classification → torsion_point_height_bound_valuation_height_bounds_5_2 → galois_conjugation_torsion → number_field_height_valuation_bounds →
    two_torsion_galois_height_bound → modular_representation_height_bound → height_bound_disjunction →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ galois_equivariant_torsion_embedding W p → j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 80) →
      height_log_bound_statement

end valuation_height_bounds_4
