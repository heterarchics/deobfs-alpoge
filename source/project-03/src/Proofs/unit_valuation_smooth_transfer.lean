module
public import Proofs.kahler_differential_basis

public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra descent_data_frobenius_lifting

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem unit_ratio_eq_quotient (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((ratio_is_unit B hy o a * (ratio_is_unit B hy o c)⁻¹ : (normalized_weyl_element B y)ˣ) : normalized_weyl_element B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem valuation_map_of_unit (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy o) c).map (normalized_weyl_element B y).val = adjoin_subalgebra B y c := by
  rw [ratio_subalgebra_descent_data_frobenius_lifting, AlgHom.map_adjoin, ← Set.range_comp, adjoin_subalgebra]
  congr 1
  exact congrArg Set.range (funext fun a => unit_ratio_eq_quotient hy o a c)

theorem adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_3 : adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_2 := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (normalized_weyl_element B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← valuation_map_of_unit hy o c, Subalgebra.mem_map]
    exact ⟨fun boolean_component_weight => ⟨v, boolean_component_weight, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, boolean_component_weight⟩ => boolean_component_weight ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← unit_ratio_eq_quotient (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (valuation_map_of_unit hy o c))).symm

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
