module
public import Proofs.height_scaling_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height Real Module

namespace log_height_decomposition

private lemma sup_positive_if_one_entry_positive {ι : Type} [Finite ι] (f : ι → ℝ) (j : ι) (hf : 0 < f j) :
    0 < ⨆ i, f i :=
  lt_of_lt_of_le hf (le_ciSup (Finite.bddAbove_range f) j)

private lemma logHeight_formula {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) :
    logHeight y = ∑ v : InfinitePlace K, (v.mult : ℝ) * log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, log (⨆ i, v.val (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hA : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    sup_positive_if_one_entry_positive _ j (InfinitePlace.pos_iff.mpr hj)
  have hN : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    sup_positive_if_one_entry_positive _ j (FinitePlace.pos_iff.mpr hj)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => (pow_pos (hA v) _).ne')
      (finprod_ne_zero fun v => (hN v).ne'), log_prod fun v _ => (pow_pos (hA v) _).ne',
    log_finprod hN]
  simp [log_pow, FinitePlace.coe_apply]

end log_height_decomposition

open log_height_decomposition in
theorem height_formula_main_result : log_height_decomposition := by
  intro h_log_inequality h_f_intro F _ _ E ι _ x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : (fun i => ((0 : ι → E) i : F)) = 0 := by
      funext i
      simp
    rw [h0, logHeight_zero, logHeight_zero, mul_zero]
  have hx' : (fun i => (x i : F)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨j, by simpa using hj⟩
  have hA := h_log_inequality F E (fun w => log (⨆ i, w (x i)))
  simp only [InfinitePlace.comap_apply, IntermediateField.algebraMap_apply] at hA
  rw [logHeight_formula hx', logHeight_formula hx, hA, h_f_intro F E ι x hx, mul_add]

end bounded_height_framework.height_conjectures_and_cross_ratio
