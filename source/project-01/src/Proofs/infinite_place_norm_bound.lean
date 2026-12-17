import Proofs.witt_vector_filtration_22

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix

namespace infinite_place_norm_bounds

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem place_bound_matrix_vector (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem place_bound_positive (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a := by
  have main_result_instance_witt_vector_weight_filtration : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp main_result_instance_witt_vector_weight_filtration
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (place_bound_matrix_vector V a w l)

end infinite_place_norm_bounds

theorem norm_attainment_statement_witt_vector_valuation_filtration_3_2 : infinite_place_norm_bounds := fun _ _ _ _ _ _ _ V a =>
  ⟨infinite_place_norm_bounds.place_bound_matrix_vector V a, infinite_place_norm_bounds.place_bound_positive V a⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
