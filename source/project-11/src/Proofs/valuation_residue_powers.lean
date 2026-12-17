import Proofs.valuation_residue_zero
import Proofs.witte_vector_valuation

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x)
include hx

private theorem valuation_pow_eq_residue {y : F} (hy : y ≠ 0) (hd : dual_derivation k x y = 1)
    (b : place_type_measure_minkowski_constructions k F)
    (n : ℤ) : scaled_hensel_lift_root k x b (y ^ n) = if n = -1 then ((b.to_fin_conversion y : ℤ) : k) else 0 := by
  have unique_derivation_implies_homogeneous_irreducibility : transcendental_separable_char_p_frobenius_coefficients k y := (smooth_point_nonvanishing_derivatives hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      scaled_hensel_lift_root k x b (y ^ n) = if n = -1 then ((b.to_fin_conversion y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← valuation_of_scaled_element_char_p_frobenius_coefficients hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have quadratic_form_real_part_nonnegativity : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with poly_map_exists
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact quadratic_form_real_part_nonnegativity hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; exact quadratic_form_real_part_nonnegativity (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have h_intro_var_2 : artin_schreier_root_char_p_frobenius_coefficients p x (y ^ n) = artin_schreier_root_char_p_frobenius_coefficients p y (y ^ n) := by
      have := frobenius_mul_twisted p hx unique_derivation_implies_homogeneous_irreducibility (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have h_locally_principal : artin_schreier_root_char_p_frobenius_coefficients p x (y ^ n) = y ^ (q - 1) := by
      rw [h_intro_var_2, hsplit, as_map_frobenius_mul p unique_derivation_implies_homogeneous_irreducibility, as_map_x_pow_p_minus_one p unique_derivation_implies_homogeneous_irreducibility, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 zero_character_bounded_denominator
      nlinarith [hp.two_le]
    have integral_valued_implies_bounded_denominator : q - 1 ≠ -1 := fun h => zero_character_bounded_denominator (by omega)
    rw [← residue_teichmuller_pth_power_general p hx b, h_locally_principal, ih _ hlt (q - 1) rfl]
    simp only [integral_valued_implies_bounded_denominator, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : dual_derivation k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have group_convolution_form : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * dual_derivation k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [group_convolution_form, residue_map_scalar_compatible hx, valuation_of_element_is_zero hx, mul_zero]

theorem valuation_inverse_pow_eq_residue (c : k) (n : ℕ) (b : place_type_measure_minkowski_constructions k F) (hb : 0 < b.to_fin_conversion (x - algebraMap k F c)) :
    scaled_hensel_lift_root k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.to_fin_conversion (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [place_type_measure_minkowski_constructions.to_fin_conversion] at hb
  have hd : dual_derivation k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, derivation_at_smooth_point_evaluates_to_one hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, valuation_pow_eq_residue hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]

theorem valuation_x_pow_eq_residue (n : ℤ) (b : place_type_measure_minkowski_constructions k F) (hb : b.to_fin_conversion x < 0) :
    scaled_hensel_lift_root k x b (x ^ n) = if n = -1 then ((b.to_fin_conversion x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [place_type_measure_minkowski_constructions.to_fin_conversion] at hb
  exact valuation_pow_eq_residue hx hx0 (derivation_at_smooth_point_evaluates_to_one hx) b n

end multivariate_polynomial_homogeneous.valuation_trace_derivations
