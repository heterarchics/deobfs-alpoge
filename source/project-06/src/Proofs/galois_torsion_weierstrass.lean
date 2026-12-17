module
public import Proofs.height_one_weighted_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F]

def height_one_good_set (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | valuation_log_at v (6 * p : F) = 0 ∧
    ((0 < -valuation_log_at v j ∧ -valuation_log_at v j < M) ∨ (0 < valuation_log_at v j ∧ ¬ (3 : ℤ) ∣ valuation_log_at v j) ∨
      (0 < valuation_log_at v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valuation_log_at v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def lies_over_height_one (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def ramification_index_of_height_one (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def valuation_fixed_by_galois_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end valuation_transfer_main

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def galois_action_on_torsion_valuation_height_bounds_5 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def galois_torsion_image_group {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, galois_action_on_torsion_valuation_height_bounds_5 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure Weierstrass_cyclotomic_data (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  e_injective : Function.Injective e
  torsion_in_range : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    galois_action_on_torsion_valuation_height_bounds_5 e σ M → σ ζ = ζ ^ M.det.val

def matrix_intertwining_or_commuting {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def height_one_good_set_two_j {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | valuation_log_at v (6 * p : F) = 0 ∧ -(M : ℤ) < valuation_log_at v j₁ ∧ -(M : ℤ) < valuation_log_at v j₂ ∧
    (good_reduction_or_nondivisibility v j₁ ∨ good_reduction_or_nondivisibility v j₂)}

noncomputable def p_to_the_one_fourth_bound (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def p_to_the_half_bound (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end valuation_height_bounds_3
