module
public import Proofs.det_over_linear_form

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem order_nat_cast_nonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ valuation_log_at w (n : L) := by
  unfold valuation_log_at
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem height_one_spectrum_mul_cancel {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : valuation_log_at w ((x : L) * y) = 0) : valuation_log_at w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : valuation_log_at w ((x : L) * y) = valuation_log_at w (x : L) + valuation_log_at w (y : L) := by
      unfold valuation_log_at
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := order_nat_cast_nonneg w x
    have := order_nat_cast_nonneg w y
    omega

end valuation_height_bounds_4.entropy_structure
