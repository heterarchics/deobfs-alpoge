module
public import Proofs.graded_complex_homotopy

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

theorem complex_boundary_is_chain_map_graded_flatness_complex_3 : complex_boundary_is_chain_map_graded_flatness_complex_2 := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [apply_diff_matrix, alternating_sum_over_subsets, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [apply_diff_matrix, apply_diff_matrix, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [apply_diff_matrix, Pi.add_apply, Matrix.mulVec_add]

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
