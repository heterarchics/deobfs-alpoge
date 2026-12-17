module
public import Proofs.galois_torsion_action
public import Proofs.isogenous_curve_torsion

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
theorem galois_equivariance_of_weierstrass_curves {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (W₁ W₂ : WeierstrassCurve K) (hΔ₁ : W₁.Δ ≠ 0)
    (delta_ne_zero : W₂.Δ ≠ 0) (p : ℕ) [Fact p.Prime]
    (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange L).toAffine.Point)
    (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange L).toAffine.Point)
    (he₁ : Function.Injective e₁ ∧ ∀ T, p • T = 0 → T ∈ e₁.range)
    (he₂ : Function.Injective e₂ ∧ ∀ T, p • T = 0 → T ∈ e₂.range)
    (ρ₁ ρ₂ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (h_psi_prop_5 : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W₁) (σ : L →ₐ[K] L) (e₁ v) =
      e₁ ((ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (rho_two_exists : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W₂) (σ : L →ₐ[K] L) (e₂ v) =
      e₂ ((ρ₂ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (hc : weierstrass_curves_isogenous_at_prime W₁ W₂ p) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 ∧
      ∀ σ : L ≃ₐ[K] L, ψ * (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) = (ρ₂ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ := by
  obtain ⟨ψ, hψ, h⟩ := exists_intertwining_matrix_isogenous_curves (L := L) hc e₁ e₂ he₁.1 he₂.1 he₁.2 he₂.2
  exact ⟨ψ, hψ, fun σ => h σ _ _ (h_psi_prop_5 σ) (rho_two_exists σ)⟩

end valuation_height_bounds_4
