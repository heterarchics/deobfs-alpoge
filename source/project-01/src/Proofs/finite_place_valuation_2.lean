import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix

namespace finite_place_valuation_properties

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem finite_place_sum_le_one_finite_place_valuation_properties {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem finite_place_neg_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end finite_place_valuation_properties

open finite_place_valuation_properties in
theorem lattice_and_region_are_additive_subgroups : finite_place_valuation_properties := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := range_of_embedding M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := bounded_set_for_places M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact finite_place_sum_le_one_finite_place_valuation_properties (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact finite_place_neg_le_one (ha w l)
  · rintro a b ⟨h_20, hao⟩ ⟨h_ball_bound_3, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact finite_place_sum_le_one_finite_place_valuation_properties (h_20 w hw l) (h_ball_bound_3 w hw l)
    · rw [Pi.add_apply]
      exact finite_place_sum_le_one_finite_place_valuation_properties (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_20, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact finite_place_neg_le_one (h_20 w hw l)
    · rw [Pi.neg_apply]
      exact finite_place_neg_le_one (hao w hw k)

end bounded_height_framework_2.witt_vector_valuation_filtration
