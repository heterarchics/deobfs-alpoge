import Proofs.jacobian_criterion_height

namespace bounded_height_framework.field_jacobian_criterion_main

theorem submatrix_height_monotonicity_field_jacobian_criterion_main_3 : submatrix_height_monotonicity_hensel_lift_main_2_2 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C differentiability_of_matrix_determinant => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C differentiability_of_matrix_determinant).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C differentiability_of_matrix_determinant).2 w fun a l => hw a (f l)

end bounded_height_framework.field_jacobian_criterion_main
