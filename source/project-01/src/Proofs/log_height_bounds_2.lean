module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework_2.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds

namespace log_height_bounds_3

variable {F : Type} [Field F] [NumberField F]

theorem poslog_bounded_by_log_height (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have log_height_bound_2 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F, w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem abs_log_bounded_by_log_height (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤ Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := poslog_bounded_by_log_height x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := poslog_bounded_by_log_height x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem finrank_mul_height_eq_logHeight (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end log_height_bounds_3

theorem restated_finrank_mul_height_eq_logHeight : log_height_bounds_3 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (log_height_bounds_3.finrank_mul_height_eq_logHeight x).symm ▸ log_height_bounds_3.abs_log_bounded_by_log_height x v⟩

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
