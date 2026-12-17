module
public import Proofs.eisenstein_power_series_2
public import Proofs.eisenstein_series_formulas_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Complex Real

theorem eisenstein_series_identity_valuation_height_bounds_5 (τ : ℍ) : period_pair_from_tau τ = period_pair_of_upper_half_plane τ 1 one_ne_zero := by
  simp [period_pair_from_tau, period_pair_of_upper_half_plane]

theorem equals_pi4_E4 (τ : ℍ) : eisenstein_g2_scaled τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [eisenstein_g2_scaled, eisenstein_series_identity_valuation_height_bounds_5, eisenstein_g2_formula]
  ring

theorem equals_pi6_E6 (τ : ℍ) : eisenstein_g3_scaled τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [eisenstein_g3_scaled, eisenstein_series_identity_valuation_height_bounds_5, eisenstein_g3_formula]
  ring

theorem equals_pi12_discriminant (τ : ℍ) :
    discriminant_j_invariant τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [discriminant_j_invariant, equals_pi4_E4, equals_pi6_E6, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem discriminant_nonzero_valuation_height_bounds_5_3 (τ : ℍ) : discriminant_j_invariant τ ≠ 0 := by
  rw [equals_pi12_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end valuation_height_bounds_4
