module
public import Mathlib

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence

theorem constant_if_zero_derivatives {σ E : Type} [Field E] [CharZero E] (f : MvPowerSeries σ E)
    (hf : ∀ j, MvPowerSeries.pderiv j f = 0) :
    f = algebraMap E (MvPowerSeries σ E) (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.c_eq_algebraMap]
  refine MvPowerSeries.pderiv.ext (fun i => ?_) ?_
  · rw [hf i, MvPowerSeries.pderiv_C]
  · rw [MvPowerSeries.constantCoeff_C]

end valuation_height_bounds_4.derivations_and_power_series_independence
