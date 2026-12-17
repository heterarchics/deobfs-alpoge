module
public import Proofs.eisenstein_power_series_2

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem power_series_map_commutes (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (Eisenstein_like_power_series p a w) = Eisenstein_like_power_series p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, Eisenstein_like_power_series, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end valuation_height_bounds_3
