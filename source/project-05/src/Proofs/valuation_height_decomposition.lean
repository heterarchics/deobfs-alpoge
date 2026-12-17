module
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem height_eq_log_valuation_div_arch (w : well_typed_assignment L) (q : ℕ) (y : L) :
    normalized_valuation_ratio_core_diophantine_approximation w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (to_fin_conversion w (q : L) : ℝ) := by
  simp [normalized_valuation_ratio_core_diophantine_approximation, to_fin_conversion]

private theorem archimedean_value_positive {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < to_fin_conversion w (q : L) := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr zero_character_bounded_denominator
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < to_fin_conversion w (q : L) := by
    unfold to_fin_conversion
    omega
  exact_mod_cast this

private theorem height_zero_when_valuation_one (w : well_typed_assignment L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    normalized_valuation_ratio_core_diophantine_approximation w q y = 0 := by
  rw [height_eq_log_valuation_div_arch, h, WithZero.log_one]
  simp

private theorem height_positive_when_valuation_lt_one {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [height_eq_log_valuation_div_arch]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (archimedean_value_positive hw)

private theorem height_negative_when_valuation_gt_one {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : normalized_valuation_ratio_core_diophantine_approximation w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [height_eq_log_valuation_div_arch]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (archimedean_value_positive hw)

private theorem height_negation_inverse (w : well_typed_assignment L) (q : ℕ) (y : L) : normalized_valuation_ratio_core_diophantine_approximation w q y⁻¹ = -normalized_valuation_ratio_core_diophantine_approximation w q y := by
  rw [height_eq_log_valuation_div_arch, height_eq_log_valuation_div_arch, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem height_neg_sq_inverse (w : well_typed_assignment L) (q : ℕ) (y : L) : normalized_valuation_ratio_core_diophantine_approximation w q (-(y ^ 2)⁻¹) = -2 * normalized_valuation_ratio_core_diophantine_approximation w q y := by
  rw [height_eq_log_valuation_div_arch, height_eq_log_valuation_div_arch, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem unit_decomposition_theorem : unit_decomposition := by
  intro L _ _ w q y hy0 hy1 hw
  have one_sub_y_ne_zero : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have h_over_y : normalized_valuation_ratio_core_diophantine_approximation w q 1 = 0 := height_zero_when_valuation_one w q (map_one _)
  have norm_val_neg_one_eq_zero : normalized_valuation_ratio_core_diophantine_approximation w q (-1) = 0 := height_zero_when_valuation_one w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := height_positive_when_valuation_lt_one hw hy0 h
    have h1 := height_zero_when_valuation_one w q hv1
    refine ⟨0, by simpa [mobius_transforms] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [truncated_valuation_sum, mobius_transforms, mobius_derivatives, Matrix.cons_val_zero, h1, h_over_y]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := height_zero_when_valuation_one w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := height_positive_when_valuation_lt_one hw one_sub_y_ne_zero h'
      refine ⟨1, by simpa [mobius_transforms] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [truncated_valuation_sum, mobius_transforms, mobius_derivatives, Matrix.cons_val_one, Matrix.cons_val_zero, h0, norm_val_neg_one_eq_zero]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := height_zero_when_valuation_one w q h'
      refine ⟨0, by simpa [mobius_transforms] using h.le, ?_, fun _ => by simpa [mobius_transforms] using h0⟩
      simp only [truncated_valuation_sum, mobius_transforms, mobius_derivatives, Matrix.cons_val_zero, h0, h1, h_over_y]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := height_negative_when_valuation_gt_one hw h
    have h_not_ge := height_negative_when_valuation_gt_one hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) y = normalized_valuation_ratio_core_diophantine_approximation w q y⁻¹ - normalized_valuation_ratio_core_diophantine_approximation w q (-(y ^ 2)⁻¹)
      rw [height_negation_inverse, height_neg_sq_inverse, truncated_valuation_sum]
      have boolean_component_weight := height_eq_log_valuation_div_arch w q (1 - y)
      rw [hv1, ← height_eq_log_valuation_div_arch] at boolean_component_weight
      rw [boolean_component_weight]
      simp only [max_def]
      split_ifs <;> linarith

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
