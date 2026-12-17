module
public import Proofs.teichmuller_matrix_separation
public import Proofs.eisenstein_series_identities
public import Proofs.modular_forms_sl2z
public import Proofs.qexpansion_algebra
public import Proofs.power_series_multidiff
public import Proofs.qparam_discriminant_cusp
public import Proofs.modular_form_vanishing_identity
public import Proofs.cyclotomic_primitive_roots
public import Proofs.nonarch_valuation_bounds

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma coeff_in_subring_implies_in_range {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma in_range_implies_coeff_in_subring {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem pdescent_coefficient_existence (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ teichmuller_ring p) ∧
      has_sum_qparam_condition p (2 * p) (fun τ => (p : ℂ) ^ 24 * eta_quotient_ratio p a b τ) β ∧
      y ∈ teichmuller_ring p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with h_c_def_2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b with h_disc_eq
  obtain ⟨d, moller_character_formula, hd⟩ := exists_integral_power_series_for_discriminant_inverse p hp
  set generator_difference := PowerSeries.map (Int.castRingHom ℂ) d with h_gen_diff
  have hS := ((power_series_identity_mod_p p a ha).sub_2 (power_series_identity_mod_p p b hb)).qexpansion_smul ((p : ℂ) ^ 2 / c)
  have h_set_eq : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * power_series_from_ZMod_vec p a - PowerSeries.C c * power_series_from_ZMod_vec p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [h_disc_eq, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [h_set_eq] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (generator_difference * generator_difference), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := power_series_coeff_divisibility p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have z_val_nonzero : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have h_const_coeff_one : PowerSeries.constantCoeff generator_difference = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_gen_diff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, moller_character_formula, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (generator_difference * generator_difference) with h_indicator_def
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (generator_difference * generator_difference) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', h_indicator_def]
    ring
  have h_gen_diff_in_range : generator_difference ∈ (PowerSeries.map (teichmuller_ring p).subtype).range :=
    coeff_in_subring_implies_in_range fun n => by
      rw [h_gen_diff, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have h_claim_4 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (teichmuller_ring p).subtype).range :=
    coeff_in_subring_implies_in_range fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact p_squared_coeff_difference_in_ring p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    in_range_implies_coeff_in_subring (mul_mem (pow_mem h_claim_4 12) (mul_mem h_gen_diff_in_range h_gen_diff_in_range)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [eta_quotient_ratio, equals_pi12_discriminant, h_c_def_2]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, h_indicator_def]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, h_const_coeff_one, mul_one, ← z_val_nonzero]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end valuation_height_bounds_3.iterate_bound_arithmetic
