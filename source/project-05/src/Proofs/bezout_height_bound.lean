module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.valuation_height_decay

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

theorem main_result_115 : valuation_extension_one_implies_bezout_height_bound := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu boolean_component_weight huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have w_j_eq_val : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb boolean_component_weight.1 (neg_eq_zero.mp this)
  have valuation_unit_if_both_le_one {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ support_finset x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((mem_support_iff_valuation_ne_one hx).mpr h)
  set T := S ∪ support_finset a ∪ support_finset b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, valuation_unit_if_both_le_one ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, valuation_unit_if_both_le_one hb hpb, boolean_component_weight.2 p hpS, one_mul]
  have h_normalized_height_2 : normalized_varying_places_height w ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht a + 2 * ht b := by
    calc normalized_varying_places_height w ≤ sum_log_abs_norm_valuation_height_bounds_5 T := height_le_sum_valuations_compl T hT
      _ ≤ sum_log_abs_norm_valuation_height_bounds_5 (S ∪ support_finset a) + sum_log_abs_norm_valuation_height_bounds_5 (support_finset b) :=
          union_le_x _ _
      _ ≤ sum_log_abs_norm_valuation_height_bounds_5 S + sum_log_abs_norm_valuation_height_bounds_5 (support_finset a) + sum_log_abs_norm_valuation_height_bounds_5 (support_finset b) := by
          gcongr; exact union_le_x _ _
      _ ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact support_sum_le_two_height a
          · exact support_sum_le_two_height b
  have habc := hA F hd w hw0 w_j_eq_val
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact ht_div_le w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have spectrum_bound := height_elem_nonneg a
  have h_spect := height_elem_nonneg b
  have zero_in_s := nonneg_valuation_height_bounds_5_2 S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have leading_coeff_abs_pos := abs_nonneg A
  nlinarith [mul_nonneg leading_coeff_abs_pos spectrum_bound, mul_nonneg leading_coeff_abs_pos h_spect, mul_nonneg leading_coeff_abs_pos zero_in_s]

end valuation_height_bounds_4
