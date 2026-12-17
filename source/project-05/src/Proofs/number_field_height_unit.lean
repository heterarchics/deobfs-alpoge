module
public import Proofs.unit_equation_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Module

private theorem height_one_eq_zero_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] : ht (1 : K) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem intermediate_field_finrank_le_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : finrank ℚ K ≤ finrank ℚ F :=
  K.toSubalgebra.toSubmodule.finrank_le

private theorem adjoin_of_subtype_image_eq_top {F : Type} [Field F] [CharZero F] (S : Set F)
    (T : Set (IntermediateField.adjoin ℚ S)) (hT : Subtype.val '' T = S) :
    IntermediateField.adjoin ℚ T = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin ℚ S)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hT]

theorem unit_equation_implies_power_sum_unit : prop_of_valuation_height_bounds_5_4 := by
  intro C hC d n hn F _ _ hF x y hxy
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {(1 : F), 1, x, y}
  let x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ {(1 : K), 1, x', y'} = ⊤ :=
    adjoin_of_subtype_image_eq_top _ _ (by simp [Set.image_insert_eq, x', y'])
  have hK : finrank ℚ K ≤ d := (intermediate_field_finrank_le_valuation_height_bounds_5 K).trans hF
  have hn' : (C d : ℝ) * (1 + ht (1 : K) + ht (1 : K)) ≤ n := by
    rw [height_one_eq_zero_valuation_height_bounds_5, add_zero, add_zero, mul_one]
    exact_mod_cast hn
  have heq : (1 : K) * x' ^ n + 1 * y' ^ n = 1 := by
    apply Subtype.ext
    simpa [x', y'] using hxy
  rcases hC d K hK 1 1 x' y' hgen one_ne_zero one_ne_zero n hn' heq with h | h
  · left
    simpa [x', y'] using congrArg (fun z : K => (z : F)) h
  · have complex_sign_to_zmod2 : Function.Injective (K.val : K →+* F).toMonoidHom := K.val.injective
    exact Or.inr ⟨complex_sign_to_zmod2.isOfFinOrder_iff.mpr h.1, complex_sign_to_zmod2.isOfFinOrder_iff.mpr h.2⟩

end valuation_height_bounds_4
