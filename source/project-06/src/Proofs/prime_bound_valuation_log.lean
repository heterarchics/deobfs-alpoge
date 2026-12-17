module
public import Proofs.supersingular_elliptic_bound
public import Proofs.prime_bound_valuation

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem prime_bound_24v_plus1 (hD : height_one_spectrum_weierstrass_data p v P u W e ρ) :
    (p : ℤ) ≤ 24 * valuation_log_at v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ decomposition_group_at_height_one F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := supersingular_bound hD h
    have h₂ := hD.valuation_lt_one_pos
    omega
  · refine prime_bound_theorem hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end valuation_height_bounds_3
