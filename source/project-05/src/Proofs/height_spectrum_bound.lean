module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain

open scoped Classical in
private theorem height_spectrum_subadditivity {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    sum_log_abs_norm_valuation_height_bounds_5 (Y.biUnion f) ≤ ∑ y ∈ Y, sum_log_abs_norm_valuation_height_bounds_5 (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [sum_log_abs_norm_valuation_height_bounds_5]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (union_le_x _ _).trans (add_le_add le_rfl ih)

theorem finite_exceptional_set_for_heights_algebraic_height_bounds_2_2 : finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion support_finset, ?_, fun v boolean_component_weight y hy hy0 ↦ ?_⟩
  · calc sum_log_abs_norm_valuation_height_bounds_5 (Y.biUnion support_finset)
        ≤ ∑ y ∈ Y, sum_log_abs_norm_valuation_height_bounds_5 (support_finset y) := height_spectrum_subadditivity Y support_finset
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (support_sum_le_two_height y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact boolean_component_weight (Finset.mem_biUnion.mpr ⟨y, hy, (mem_support_iff_valuation_ne_one hy0).mpr h⟩)

end valuation_height_bounds_4.algebraic_height_bounds
