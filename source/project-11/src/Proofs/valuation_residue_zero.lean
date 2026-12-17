import Proofs.valuation_iterate_laws

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem valuation_argument_scaling {x t : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (_ht : transcendental_separable_char_p_frobenius_coefficients k t) (P : place_type_measure_minkowski_constructions k F)
    (h : F) : scaled_hensel_lift_root k t P h = scaled_hensel_lift_root k x P (h * dual_derivation k x t) := by
  unfold scaled_hensel_lift_root
  rw [derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth P) hx t]
  congr 1
  ring

private theorem residue_at_unit_equivalence {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) (h : F) :
    scaled_hensel_lift_root k x P h = scaled_hensel_lift_root k P.u P (h * dual_derivation k P.u x) :=
  valuation_argument_scaling (unit_of_regular_function_is_smooth P) hx P h

private theorem residue_of_unit_is_zero (P : place_type_measure_minkowski_constructions k F) {g : F} (hg : P.1 g ≤ 1) :
    scaled_hensel_lift_root k P.u P g = 0 :=
  residue_map_vanishes_on_small (unit_of_regular_function_is_smooth P) P (by
    rw [derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P), mul_one]
    exact hg)

private theorem residue_of_scaled_power_is_zero (P : place_type_measure_minkowski_constructions k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    scaled_hensel_lift_root k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [residue_map_scalar_compatible (unit_of_regular_function_is_smooth P), power_of_u]
  simp [hn]

private theorem residue_of_bounded_function_is_zero (P : place_type_measure_minkowski_constructions k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → scaled_hensel_lift_root k P.u P (dual_derivation k P.u f) = 0 := by
  have hsep := unit_of_regular_function_is_smooth P
  have hu0 : P.u ≠ 0 := P.valuation_uniformizer_properties.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact residue_of_unit_is_zero P (residue_valuation_le_one P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have left_cancellation_x : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [left_cancellation_x, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.valuation_sub_algebra_map_lt_one hf
        rw [← P.int_valuation_of_residue_char_positive (mul_ne_zero h0 hu0), P.valuation_mul_valuation_padic_decomposition h0 hu0, P.valuation_uniformizer_properties.2.1] at hlt
        exact (P.nonneg_int_valuation_when_val_le_one _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : dual_derivation k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, derivation_at_smooth_point_evaluates_to_one hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, residue_map_additive_valuation_trace_derivations hsep, ih g hreg, hd,
      residue_of_scaled_power_is_zero P _ (by omega), add_zero]

private theorem valuation_of_unit_times_element_is_zero (P : place_type_measure_minkowski_constructions k F) (f : F) :
    scaled_hensel_lift_root k P.u P (dual_derivation k P.u f) = 0 := by
  refine residue_of_bounded_function_is_zero P (-P.to_fin_conversion f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.nonneg_int_valuation_when_val_le_one, P.valuation_mul_valuation_padic_decomposition hf (pow_ne_zero _ P.valuation_uniformizer_properties.2.2), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree,
      P.valuation_uniformizer_properties.2.1]
    omega

theorem valuation_of_scaled_element_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) :
    scaled_hensel_lift_root k x P (dual_derivation k x f / f) = (P.to_fin_conversion f : k) := by
  have hsep := unit_of_regular_function_is_smooth P
  have hu0 : P.u ≠ 0 := P.valuation_uniformizer_properties.2.2
  set m := P.to_fin_conversion f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.v_as_polynomial_in_V hw0, hw, P.valuation_mul_valuation_padic_decomposition hf (zpow_ne_zero _ hu0), P.valuation_pow_additive_valuation_derivation_degree, P.valuation_uniformizer_properties.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have nonvanishing_log_representation : dual_derivation k P.u f / f =
      dual_derivation k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, derivation_at_smooth_point_evaluates_to_one hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [residue_at_unit_equivalence hx, ← mul_div_right_comm, mul_comm,
    ← derivation_chain_rule_valuation_trace_derivations hsep hx f, nonvanishing_log_representation, residue_map_additive_valuation_trace_derivations hsep, residue_map_scalar_compatible hsep, power_of_u,
    residue_of_unit_is_zero P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact residue_valuation_le_one P hwv.le

theorem valuation_of_element_is_zero {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) (f : F) :
    scaled_hensel_lift_root k x P (dual_derivation k x f) = 0 := by
  rw [residue_at_unit_equivalence hx, mul_comm, ← derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth P) hx f]
  exact valuation_of_unit_times_element_is_zero P f

end multivariate_polynomial_homogeneous.valuation_trace_derivations
