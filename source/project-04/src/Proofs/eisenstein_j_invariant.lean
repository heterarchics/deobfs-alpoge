module
public import Proofs.eisenstein_series_formulas_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem eisenstein_series_weight_one_period_pair_identity (τ : ℍ) : period_pair_of_upper_half_plane τ 1 one_ne_zero = period_pair_from_tau τ := by
  unfold period_pair_of_upper_half_plane period_pair_from_tau
  congr 1
  exact one_mul _

private theorem eisenstein_g2_scaled_equals_two_pi_pow4_times_E4 (τ : ℍ) :
    eisenstein_g2_scaled τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [eisenstein_g2_scaled, ← eisenstein_series_weight_one_period_pair_identity, eisenstein_g2_formula]
  field_simp

private theorem eisenstein_g3_scaled_equals_two_pi_pow6_times_E6 (τ : ℍ) :
    eisenstein_g3_scaled τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [eisenstein_g3_scaled, ← eisenstein_series_weight_one_period_pair_identity, eisenstein_g3_formula]
  field_simp

private theorem discriminant_j_invariant_equals_two_pi_pow12_times_discriminant (τ : ℍ) :
    discriminant_j_invariant τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [discriminant_j_invariant, eisenstein_g2_scaled_equals_two_pi_pow4_times_E4, eisenstein_g3_scaled_equals_two_pi_pow6_times_E6,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem j_invariant_two_definitions_agree : j_equals_analytic_j_valuation_height_bounds_5 := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [j_invariant_ratio, discriminant_j_invariant_equals_two_pi_pow12_times_discriminant, eisenstein_g2_scaled_equals_two_pi_pow4_times_E4, modular_j_invariant_ratio, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end valuation_height_bounds_4
