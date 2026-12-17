module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def height_one_weighted_sum (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (valuation_log_at w j₁ : ℝ) + min 0 (valuation_log_at w j₂ : ℝ))

def height_one_spectrum_bound_condition_valuation_height_bounds_5 (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  height_one_weighted_sum p A w j₁ j₂ + N * g ≤ valuation_log_at w ρ

noncomputable def restricted_height_sum_single_j {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : valuation_log_at v (6 * p : F) = 0 ∧
      ((0 < -valuation_log_at v j ∧ -valuation_log_at v j < M) ∨ (0 < valuation_log_at v j ∧ ¬ (3 : ℤ) ∣ valuation_log_at v j) ∨
        (0 < valuation_log_at v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valuation_log_at v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def global_height_bound_statement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def threshold_weight_reduction_data : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → cyclotomic_subring p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), pseudodifferential_structure t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, height_one_weighted_sum p A w (algebraMap K L (j_invariant_variant W₁)) (algebraMap K L (j_invariant_variant W₂)) ≤
            valuation_log_at w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            modular_j_invariant_ratio τ₁ = σ (algebraMap K L (j_invariant_variant W₁)) ∧ modular_j_invariant_ratio τ₂ = σ (algebraMap K L (j_invariant_variant W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def height_bound_under_conditions_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    has_complex_multiplication W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ galois_equivariant_torsion_embedding W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * restricted_height_sum_single_j M p (j_invariant_variant W) ≤
        10 ^ 36 * (ht (j_invariant_variant W) + log p ^ 3)

def implication_to_height_bound_valuation_height_bounds_5 : Prop := kohnen_existence → height_bound_under_conditions_valuation_height_bounds_5_3

def implication_to_two_conclusions : Prop := kohnen_existence → non_cm_prime_bound ∧ isogeny_pair_prime_bound

def height_lower_bound_from_upper_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → height_bound_condition_valuation_height_bounds_5 F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * restricted_height_sum_single_j ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def chain_to_final_result_valuation_height_bounds_5_3 : Prop :=
  height_lower_bound_from_upper_valuation_height_bounds_5_3 → height_bound_under_conditions_valuation_height_bounds_5_3 → non_cm_prime_bound → cm_prime_isogeny_condition

def good_reduction_or_nondivisibility {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  valuation_log_at v j < 0 ∨ (0 < valuation_log_at v j ∧ ¬ (3 : ℤ) ∣ valuation_log_at v j) ∨
    (0 < valuation_log_at v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valuation_log_at v (j - 1728))

noncomputable def restricted_height_sum_two_j {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : valuation_log_at v (6 * p : F) = 0 ∧ -(M : ℤ) < valuation_log_at v j₁ ∧
      -(M : ℤ) < valuation_log_at v j₂ ∧ (good_reduction_or_nondivisibility v j₁ ∨ good_reduction_or_nondivisibility v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def two_curve_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → no_nontrivial_lattice_scaling W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → weierstrass_curves_isogenous_at_prime W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * restricted_height_sum_two_j M p (j_invariant_variant W₁) (j_invariant_variant W₂) ≤
        10 ^ 36 * (ht (j_invariant_variant W₁) + ht (j_invariant_variant W₂) + log p ^ 3)

def implication_to_two_curve_bound : Prop := kohnen_existence → two_curve_height_bound_valuation_height_bounds_5_3

def height_bound_main_proposition_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → height_bound_condition_valuation_height_bounds_5 F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * restricted_height_sum_two_j ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end valuation_height_bounds_4
