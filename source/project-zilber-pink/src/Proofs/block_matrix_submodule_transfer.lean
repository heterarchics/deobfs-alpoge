import Proofs.number_field_repr_matrix

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

private theorem block_matrix_submodule_map {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ) (X' : M.Sub κ') :
    (X.preimage_2 a).sum_submodule (X'.preimage_2 a') = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromBlocks a 0 0 a') (X.sum_submodule X') :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, block_diag_matrix_vec, graded_map_preserves_zero, add_zero, zero_add]
    rfl

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F} (valuation_frame_bundle : compatible_basis_structure (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def indicator_on_two_labels (S : B.M.Sub ι) : A.M.Sub (ι × integral_data F) :=
  matroid_structure_entropy_decomposition_determinant_3.g_S_bound (repr_matrix_forward ω e ι) (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S))

omit [Fintype κ] in
private theorem bottom_submodule_trivial :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) (⊥ : A.M.Sub (ι × integral_data F)) = ⊥ := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot (by rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, matrix_inverse_right, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations])

omit [Fintype κ] in
private theorem map_eq_comap_for_sum_type (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) Z = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι)) Z := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (by rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, matrix_inverse_left, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations])
    (by rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, matrix_inverse_right, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]) Z

private theorem block_matrix_submodule_product {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t X) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t X) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (Matrix.fromBlocks t 0 0 t) (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O X X) := by
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O, matroid_structure_entropy_decomposition_determinant_3.g_S_bound]
  rw [integer_matrix_height_bounds.map_from_blocks, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromBlocks_eq_prod]

theorem map_submodule_commutes_with_transfer (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    indicator_on_two_labels valuation_frame_bundle e (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : B.M.Sub κ) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (scaled_repr_matrix e t) (indicator_on_two_labels valuation_frame_bundle e S) := by
  unfold indicator_on_two_labels
  rw [valuation_frame_bundle.st.map, block_matrix_lattice_determinant.matrix_det_basis_change ω valuation_frame_bundle.b_eq, ← integer_matrix_height_bounds.action_image_mul, ← matrix_block_intertwining,
    integer_matrix_height_bounds.action_image_mul]
  exact congrArg _ (block_matrix_submodule_product _ _)

theorem integer_matrix_map_submodule_commutes (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    indicator_on_two_labels valuation_frame_bundle e (S.map (matrix_map_int_to_ring F t) : B.M.Sub κ) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t) (indicator_on_two_labels valuation_frame_bundle e S) := by
  have h : (matrix_map_int_to_ring F t : Matrix κ ι F) = quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 F) t) := by ext; simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]
  rw [h, map_submodule_commutes_with_transfer, integer_matrix_to_e_basis]

theorem equiv_map_submodule_commutes (f : ι ≃ κ) (S : B.M.Sub ι) :
    indicator_on_two_labels valuation_frame_bundle e (S.map (equivalence_permutation_matrix F f) : B.M.Sub κ) =
      matroid_structure_entropy_decomposition_determinant_3.perm_2 (f.prodCongr (Equiv.refl (integral_data F))) (indicator_on_two_labels valuation_frame_bundle e S) := by
  rw [← block_matrix_lattice_determinant.change_ring_equiv_index, integer_matrix_map_submodule_commutes, block_matrix_lattice_determinant.block_matrix_equiv_e, matroid_structure_entropy_decomposition_determinant_3.g_S_bound,
    block_matrix_lattice_determinant.change_ring_equiv_index]

theorem comap_submodule_eq_transfer (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    indicator_on_two_labels valuation_frame_bundle e (S.preimage_2 (matrix_map_int_to_ring F t) : B.M.Sub ι) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t)) (indicator_on_two_labels valuation_frame_bundle e S) := by
  classical
  have hV := matrix_block_intertwining ω e (matrix_map_int_to_ring (𝓞 F) t)
  rw [integer_matrix_to_q_basis, integer_matrix_to_e_basis] at hV
  have hN : Matrix.fromBlocks (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ F)) t) 0 0 (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ F)) t) *
      repr_matrix_inverse ω e ι = repr_matrix_inverse ω e κ * scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t := by
    calc _ = repr_matrix_inverse ω e κ * (repr_matrix_forward ω e κ * Matrix.fromBlocks (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ F)) t) 0 0
            (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ F)) t)) * repr_matrix_inverse ω e ι := by
          rw [← Matrix.mul_assoc, matrix_inverse_right, Matrix.one_mul]
      _ = repr_matrix_inverse ω e κ * scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrix_inverse_left, Matrix.mul_one]
  unfold indicator_on_two_labels
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O, matroid_structure_entropy_decomposition_determinant_3.g_S_bound]
  rw [valuation_frame_bundle.st.comap, block_matrix_lattice_determinant.change_ring_block_matrix, block_matrix_submodule_map, ← integer_matrix_height_bounds.map_from_blocks, map_eq_comap_for_sum_type,
    map_eq_comap_for_sum_type, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, ← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, ← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, hN]

theorem inf_comap_eq_transfer (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    indicator_on_two_labels valuation_frame_bundle e (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction t) (⊥ : B.M.Sub κ)) =
      matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (scaled_repr_matrix e t) (indicator_on_two_labels valuation_frame_bundle e S) := by
  have hX : valuation_frame_bundle.st.e ι (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction t) (⊥ : B.M.Sub κ)) =
      matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (valuation_frame_bundle.st.e ι S) := by
    rw [map_inf, valuation_frame_bundle.st.comap, map_bot, block_matrix_lattice_determinant.matrix_det_basis_change ω valuation_frame_bundle.b_eq]
    rfl
  have one_point_weighted_sum_probabilistic_independence_bounds : matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (valuation_frame_bundle.st.e ι S)) (matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (valuation_frame_bundle.st.e ι S)) =
      matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (repr_matrix_forward ω e κ * Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t))
        (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S)) := by
    dsimp only [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff]
    rw [integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, bottom_submodule_trivial,
      integer_matrix_height_bounds.map_from_blocks, integer_matrix_height_bounds.prod_inf_fromBlocks_eq_prod_inf]
  unfold indicator_on_two_labels
  rw [hX, one_point_weighted_sum_probabilistic_independence_bounds, matrix_block_intertwining, integer_matrix_height_bounds.action_t_mul_eq_action]

theorem transfer_scales_measure (S : B.M.Sub ι) : finite_strict_complete_distance.theta_log_map (indicator_on_two_labels valuation_frame_bundle e S) = 2 * (finrank ℚ F : ℝ) * finite_strict_complete_distance.theta_log_map S := by
  have h := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S))
  rw [bottom_submodule_trivial, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero, finite_strict_complete_distance.rank_direct_sum_additive, valuation_frame_bundle.st.theta_log_map,
    Fintype.card_fin] at h
  rw [indicator_on_two_labels, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, ← h]
  ring

theorem transfer_preserves_finite_index {S : B.M.Sub ι} (hS : B.sub_module_closure_inductive S) : A.sub_module_closure_inductive (indicator_on_two_labels valuation_frame_bundle e S) :=
  matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (valuation_frame_bundle.word ι S hS) (valuation_frame_bundle.word ι S hS))

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
