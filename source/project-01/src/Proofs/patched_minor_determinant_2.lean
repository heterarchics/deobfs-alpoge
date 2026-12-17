module
public import Proofs.patched_minor_determinant
public import Proofs.cofactor_adjugate_identities

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open Matrix bounded_height_framework_2.graded_localization_algebra valuation_ring_division_transfer char_zero_construction

public theorem patched_minor_determinant_identity_holds : patched_minor_determinant_identity := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, ratio_le_sum_cross⟩ := π.h_minor_is_unit
  have hX : (Matrix.of fun i a => patched_minor_value π id (I i) a) =
      (Matrix.of fun b i => π.graded_localization.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.action_2 a) := by
    ext i a
    simp [patched_minor_value, Matrix.mul_diagonal, π.as_determinant]
  have fiber_product_construction := (main_result_117 _ _ _ _ _ _ π.graded_localization π.injective).2.2.2 I π.base
  rw [← ratio_le_sum_cross] at fiber_product_construction
  have hw : ∏ a, Ring.inverse (π.action_2 a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [algebraic_patch_data.action_2, first_entry_indicator, ← ratio_le_sum_cross, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.as_determinant]
  have hC : (Matrix.of fun b i => π.graded_localization.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.graded_localization.minor I := by
    rw [← v.isUnit.mul_left_inj, fiber_product_construction]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
