module

public import Proofs.elliptic_curve_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Height Real elliptic_curve_height_bounds

private theorem abs_val_attains_sup {L : Type} [Field L] {r : ℕ} (β : Fin (r + 1) → L)
    (w : AbsoluteValue L ℝ) : ∃ i, w (β i) = ⨆ j, w (β j) :=
  exists_eq_ciSup_of_finite

theorem log_height_product_formula_holds : log_height_product_formula := by
  intro L _ _ r β hβ
  choose c hc using fun w : AbsoluteValue L ℝ => abs_val_attains_sup β w
  refine ⟨fun w => c w.1, fun w => c w.1, ?_⟩
  have kernel_nonzero : β ≠ 0 := fun h => hβ 0 (congrFun h 0)
  have hpos : ∀ w : AbsoluteValue L ℝ, 0 < w (β (c w)) := fun w => w.pos (hβ _)
  have e₁ : ∀ v : InfinitePlace L, (⨆ i, v (β i)) = v (β (c v.1)) := fun v => (hc v.1).symm
  have e₂ : ∀ v : FinitePlace L, (⨆ i, v (β i)) = v (β (c v.1)) := fun v => (hc v.1).symm
  have p₁ : ∀ v : InfinitePlace L, 0 < v (β (c v.1)) := fun v => hpos v.1
  have p₂ : ∀ v : FinitePlace L, 0 < v (β (c v.1)) := fun v => hpos v.1
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq kernel_nonzero]
  simp only [e₁, e₂]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (p₁ v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) p₂).ne',
    Real.log_prod fun v _ => (pow_pos (p₁ v) _).ne', Real.log_finprod p₂]
  simp only [Real.log_pow]

end valuation_height_bounds_4
