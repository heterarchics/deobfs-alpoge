module
public import Proofs.power_series_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

instance mv_power_series_is_domain_derivations_and_power_series_independence {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev fraction_ring_mv_power_series_alg_closure (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev intermediate_field_adjoin_images {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (fraction_ring_mv_power_series_alg_closure F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d) (Φ (w (witt_index_inr_inr_inr_inl l))))

end valuation_height_bounds_3.derivations_and_power_series_independence
