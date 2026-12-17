module
public import Mathlib

@[expose] public section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

theorem derivation_extends_to_fraction_ring_derivations_and_power_series_independence {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) :
    ∃ D' : Derivation R (FractionRing A) (FractionRing A),
      ∀ a, D' (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) := by
  have : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let φ : Ω[FractionRing A⁄R] →ₗ[FractionRing A] FractionRing A :=
    (TensorProduct.AlgebraTensorModule.rid A (FractionRing A) (FractionRing A)).toLinearMap ∘ₗ
      (D.liftKaehlerDifferential.baseChange (FractionRing A)) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (FractionRing A)).symm.toLinearMap
  refine ⟨φ.compDer (KaehlerDifferential.D R (FractionRing A)), fun a => ?_⟩
  simp [φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

end valuation_height_bounds_3.derivations_and_power_series_independence
