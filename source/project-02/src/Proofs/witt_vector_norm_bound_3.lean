import Proofs.frame_implication_chain

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem main_result_module_statement : uniform_to_system := by
  intro first_coord_increases proj_omega_action k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm scaled_transcendence_basis
  obtain ⟨p1, p2, -⟩ := proj_omega_action k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (first_coord_increases k _ r _).1.mp (p1 scaled_transcendence_basis.1)
    refine ⟨σ, _, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mul scaled_transcendence_basis (c := ((exponential_weight_set Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (scaled_transcendence_basis.2 ▸ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h1 i)
    have h3 : exponential_weight_set Q f' = Matrix.of g * exponential_weight_set Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (exponential_weight_set Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have reduction_coordinate_height_dichotomy := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨reduction_coordinate_height_dichotomy, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨exponential_weight_set Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (exponential_weight_set Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => reduction_coordinate_height_dichotomy (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have z_sub_x_ne_zero : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, z_sub_x_ne_zero, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
