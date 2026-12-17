module
public import Proofs.minimal_weierstrass_equation

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure height_one_spectrum_weierstrass_data {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  lower_bound_on_M : 5 ≤ p
  good : minimal_weierstrass_equation (P.valuation L) W
  injective : Function.Injective e
  local_height_multiplicativity_under_base_change : ∀ r : F, valuation_log_at P (algebraMap F L r) = Nat.card (decomposition_group_at_height_one F P) * valuation_log_at v r
  ratio : ∀ c, algebraMap F L (ρ c) = division_polynomial_product W p (e (zmod_pair_selector p c))
  deficiency_sum : ∑ c, valuation_log_at v (ρ c) = -12 * valuation_log_at v (p : F)
  root_multiplicity_le_degree_frobenius_polynomial_weights : ∀ c, valuation_log_at v (ρ c) ≤ 0
  valuation_lt_one_pos : 0 < valuation_log_at v (p : F)
  scalar : ∀ σ ∈ decomposition_group_at_height_one F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (decomposition_group_at_height_one F P) ≤
    12 * Nat.card ↥(decomposition_group_at_height_one F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end valuation_height_bounds_3
