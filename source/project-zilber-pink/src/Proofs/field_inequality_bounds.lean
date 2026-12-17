module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
namespace encoding_decoding_and_field_inequality

theorem le_inv_T_pow4 {c R auxiliary_structure_analytic_functions_and_graded_rings N : ℝ} {d Ω t q is_clearable_by_scaling : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (h_integrally_closed : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings)
    (hN : 0 < N) (ht : c * auxiliary_structure_analytic_functions_and_graded_rings ≤ t) (ht' : (t : ℝ) < c * auxiliary_structure_analytic_functions_and_graded_rings + 1) (h_card_eq_5 : 2 * t < Ω) (hq : 0 < q)
    (h_clearable_product : 0 < is_clearable_by_scaling) :
    (d : ℝ) * ⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * is_clearable_by_scaling / q + R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling + auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have r_nonneg : (0 : ℝ) < R := by linarith
  have r_pow_nonneg : (0 : ℝ) < auxiliary_structure_analytic_functions_and_graded_rings := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have sub_equiv_mapped : (0 : ℝ) < is_clearable_by_scaling := by exact_mod_cast h_clearable_product
  have h_two_t_lt_omega : (2 : ℝ) * t < Ω := by exact_mod_cast h_card_eq_5
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_omega_ne_zero : (0 : ℝ) < Ω := by linarith
  have h_c_sq_bound : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have norm_inv_two_complex_le_one : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have h_applied_10 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have card_eq_rank_sum : 1 ≤ c * auxiliary_structure_analytic_functions_and_graded_rings := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ / q ≤ 10 * c ^ 5 * (R * is_clearable_by_scaling / q) := by
    rw [show 10 * c ^ 5 * (R * is_clearable_by_scaling / q) = 10 * c ^ 5 * (R * is_clearable_by_scaling) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ : ℝ) ≤ c ^ 3 * R * is_clearable_by_scaling := Nat.floor_le (by positivity)
    have h_nm : (0 : ℝ) < R * is_clearable_by_scaling := mul_pos r_nonneg sub_equiv_mapped
    calc (d : ℝ) * ⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ ≤ c * (c ^ 3 * R * is_clearable_by_scaling) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * is_clearable_by_scaling) := by ring
      _ ≤ 10 * c ^ 5 * (R * is_clearable_by_scaling) := mul_le_mul_of_nonneg_right (by linarith) h_nm.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling) = 10 * c ^ 5 * R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * auxiliary_structure_analytic_functions_and_graded_rings) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) h_omega_ne_zero.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * auxiliary_structure_analytic_functions_and_graded_rings) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * auxiliary_structure_analytic_functions_and_graded_rings)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * auxiliary_structure_analytic_functions_and_graded_rings) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have h_ratio_in_oval : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have exponential_inverse_for_level_two : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow exponential_inverse_for_level_two d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := h_ratio_in_oval.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * auxiliary_structure_analytic_functions_and_graded_rings / Ω := by
      rw [le_div_iff₀ h_omega_ne_zero]
      have hc1 : c * 1 ≤ c * (c * auxiliary_structure_analytic_functions_and_graded_rings) := mul_le_mul_of_nonneg_left card_eq_rank_sum hc0.le
      have hct : c * t ≤ c * (c * auxiliary_structure_analytic_functions_and_graded_rings + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * auxiliary_structure_analytic_functions_and_graded_rings := by nlinarith
    have hfin : 8 * c ^ 2 * auxiliary_structure_analytic_functions_and_graded_rings / Ω ≤ 10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by
      rw [show 10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) = 10 * c ^ 5 * auxiliary_structure_analytic_functions_and_graded_rings / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right norm_inv_two_complex_le_one r_pow_nonneg.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * is_clearable_by_scaling / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling) +
        10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by linarith
    _ = _ := by ring

theorem field_inequality_lower_bound {c R auxiliary_structure_analytic_functions_and_graded_rings : ℝ} {Ω t q is_clearable_by_scaling : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (h_integrally_closed : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings)
    (ht' : (t : ℝ) < c * auxiliary_structure_analytic_functions_and_graded_rings + 1) (sym_implies : 1 ≤ Ω) (h_card_eq_5 : Ω ≤ 2 * t) (hq : 0 < q) (h_clearable_product : 0 < is_clearable_by_scaling) :
    1 ≤ 10 * c ^ 5 * (R * is_clearable_by_scaling / q + R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling + auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have r_pow_nonneg : (0 : ℝ) < auxiliary_structure_analytic_functions_and_graded_rings := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have sub_equiv_mapped : (0 : ℝ) < is_clearable_by_scaling := by exact_mod_cast h_clearable_product
  have h_omega_ne_zero : (0 : ℝ) < Ω := by exact_mod_cast sym_implies
  have h_is_symm_3 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast h_card_eq_5
  have card_eq_rank_sum : 1 ≤ c * auxiliary_structure_analytic_functions_and_graded_rings := by nlinarith
  have h_applied_10 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have deriv_integrability : c * auxiliary_structure_analytic_functions_and_graded_rings ≤ c ^ 5 * auxiliary_structure_analytic_functions_and_graded_rings := mul_le_mul_of_nonneg_right h_applied_10 r_pow_nonneg.le
  have h_omega_le : (Ω : ℝ) ≤ 10 * c ^ 5 * auxiliary_structure_analytic_functions_and_graded_rings := by linarith
  have log_bound_2 : 1 ≤ 10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) := by
    rw [show 10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) = 10 * c ^ 5 * auxiliary_structure_analytic_functions_and_graded_rings / Ω by ring, le_div_iff₀ h_omega_ne_zero]
    linarith
  have hA : (0 : ℝ) ≤ R * is_clearable_by_scaling / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (auxiliary_structure_analytic_functions_and_graded_rings / Ω) := log_bound_2
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end encoding_decoding_and_field_inequality
end additive_combinatorics_sieve.Field
