module
public import Proofs.root_separation_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.quadratic_form_reduction

open Real Module NumberField diophantine_approximation_height_bounds

namespace height_bounds_3

variable {L : Type} [Field L] [NumberField L]

theorem finrank_mul_logHeight_eq (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem mult_times_log_le_logHeight (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem log_norm_embedding_le_logHeight (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := mult_times_log_le_logHeight (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have nonvanishing_log_representation : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have h_nonzero_conductor : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end height_bounds_3

theorem archimedean_height_bound_holds : height_bounds_3 := by
  intro L _ _ σ x
  rw [height_bounds_3.finrank_mul_logHeight_eq]
  exact height_bounds_3.log_norm_embedding_le_logHeight σ x

end bounded_height_framework.quadratic_form_reduction
