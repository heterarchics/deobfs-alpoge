import Proofs.number_field_repr_matrix

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

private theorem submodule_map_block_diagonal {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.reindex_T a).Sub_sum (X'.reindex_T a') = matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.fromBlocks a 0 0 a') (X.Sub_sum X') :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => by
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matrix_toLin_fromBlocks, mulVec_zero_2, add_zero, zero_add]
    rfl

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F} (valuation_frame_bundle : structure_with_basis_and_compatibility (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def extend_submodule_to_product (S : B.M.Sub ι) : A.M.Sub (ι × integral_data F) :=
  adelic_structure.mapped_sub (repr_matrix_forward ω e ι) (adelic_structure.sub_equiv_congr (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S))

omit [Fintype κ] in
private theorem bottom_submodule_trivial :
    matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) (⊥ : A.M.Sub (ι × integral_data F)) = ⊥ := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot (by rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_right, integer_matrix_height_bounds.map_matrix_one_is_one])

omit [Fintype κ] in
private theorem submodule_map_eq_from_blocks (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) Z =
        matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι)) Z := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (by rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_left, integer_matrix_height_bounds.map_matrix_one_is_one])
    (by rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_right, integer_matrix_height_bounds.map_matrix_one_is_one]) Z

private theorem quadratic_form_block_diagonal {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    adelic_structure.sub_equiv_congr (adelic_structure.mapped_sub t X) (adelic_structure.mapped_sub t X) =
        adelic_structure.mapped_sub (Matrix.fromBlocks t 0 0 t) (adelic_structure.sub_equiv_congr X X) := by
  dsimp only [adelic_structure.sub_equiv_congr, adelic_structure.mapped_sub]
  rw [integer_matrix_height_bounds.map_int_matrix_from_blocks_integer_matrix_height_bounds_2, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromBlocks]

theorem map_commutes_with_reduction_mod_p (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    extend_submodule_to_product valuation_frame_bundle e (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : B.M.Sub κ) =
        adelic_structure.mapped_sub (scaled_repr_matrix e t) (extend_submodule_to_product valuation_frame_bundle e S) := by
  unfold extend_submodule_to_product
  rw [valuation_frame_bundle.st.map, block_matrix_lattice_determinant.basis_map_commutes_with_lifting ω valuation_frame_bundle.b_eq, ← integer_matrix_height_bounds.minor_of_product,
      ← matrix_block_intertwining,
    integer_matrix_height_bounds.minor_of_product]
  exact congrArg _ (quadratic_form_block_diagonal _ _)

theorem map_commutes_with_integer_matrix_reduction (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    extend_submodule_to_product valuation_frame_bundle e (S.map (matrix_map_int_to_ring F t) : B.M.Sub κ) =
        adelic_structure.mapped_sub (scalar_block_matrix_algebraic_number_theory_minkowski_3 (integral_data F) t) (extend_submodule_to_product valuation_frame_bundle e S) := by
  have h : (matrix_map_int_to_ring F t : Matrix κ ι F) = matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring (𝓞 F) t) := by ext; simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring]
  rw [h, map_commutes_with_reduction_mod_p, integer_matrix_to_e_basis]

theorem equiv_map_submodule_commutes (f : ι ≃ κ) (S : B.M.Sub ι) :
    extend_submodule_to_product valuation_frame_bundle e (S.map (equivalence_permutation_matrix F f) : B.M.Sub κ) =
      adelic_structure.bounded_equiv (f.prodCongr (Equiv.refl (integral_data F))) (extend_submodule_to_product valuation_frame_bundle e S) := by
  rw [← block_matrix_lattice_determinant.change_ring_equiv_index, map_commutes_with_integer_matrix_reduction, block_matrix_lattice_determinant.block_matrix_equiv_e, adelic_structure.mapped_sub,
    block_matrix_lattice_determinant.change_ring_equiv_index]

theorem sub_module_map_commute (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    extend_submodule_to_product valuation_frame_bundle e (S.reindex_T (matrix_map_int_to_ring F t) : B.M.Sub ι) =
      matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (integral_data F) t)) (extend_submodule_to_product valuation_frame_bundle e S) := by
  classical
  have hV := matrix_block_intertwining ω e (matrix_map_int_to_ring (𝓞 F) t)
  rw [integer_matrix_to_q_basis, integer_matrix_to_e_basis] at hV
  have hN : Matrix.fromBlocks (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ F)) t) 0 0 (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ F)) t) *
      repr_matrix_inverse ω e ι = repr_matrix_inverse ω e κ * scalar_block_matrix_algebraic_number_theory_minkowski_3 (integral_data F) t := by
    calc _ = repr_matrix_inverse ω e κ * (repr_matrix_forward ω e κ * Matrix.fromBlocks
          (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ F)) t) 0 0
            (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ F)) t)) * repr_matrix_inverse ω e ι := by
          rw [← Matrix.mul_assoc, matrix_inverse_right, Matrix.one_mul]
      _ = repr_matrix_inverse ω e κ * scalar_block_matrix_algebraic_number_theory_minkowski_3 (integral_data F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrix_inverse_left,
              Matrix.mul_one]
  unfold extend_submodule_to_product
  dsimp only [adelic_structure.sub_equiv_congr, adelic_structure.mapped_sub]
  rw [valuation_frame_bundle.st.comap, block_matrix_lattice_determinant.basis_change_int_matrix, submodule_map_block_diagonal, ← integer_matrix_height_bounds.map_int_matrix_from_blocks_integer_matrix_height_bounds_2,
      submodule_map_eq_from_blocks,
    submodule_map_eq_from_blocks, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, ← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, hN]

theorem sub_module_inf_map_commute (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    extend_submodule_to_product valuation_frame_bundle e (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) (⊥ : B.M.Sub κ)) =
      adelic_structure.psi_bot_comap (scaled_repr_matrix e t) (extend_submodule_to_product valuation_frame_bundle e S) := by
  have hX : valuation_frame_bundle.st.e ι (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) (⊥ : B.M.Sub κ)) =
      adelic_structure.psi_bot_comap (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (valuation_frame_bundle.st.e ι S) := by
    rw [map_inf, valuation_frame_bundle.st.comap, map_bot, block_matrix_lattice_determinant.basis_map_commutes_with_lifting ω valuation_frame_bundle.b_eq]
    rfl
  have morphism_evaluation_at_points : adelic_structure.sub_equiv_congr (adelic_structure.psi_bot_comap (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (valuation_frame_bundle.st.e ι S))
      (adelic_structure.psi_bot_comap (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (valuation_frame_bundle.st.e ι S)) =
      adelic_structure.psi_bot_comap (repr_matrix_forward ω e κ * Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t))
        (adelic_structure.sub_equiv_congr (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S)) := by
    dsimp only [adelic_structure.sub_equiv_congr, adelic_structure.psi_bot_comap]
    rw [integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, bottom_submodule_trivial,
      integer_matrix_height_bounds.map_int_matrix_from_blocks_integer_matrix_height_bounds_2, integer_matrix_height_bounds.block_matrix_pairing_decomposition]
  unfold extend_submodule_to_product
  rw [hX, morphism_evaluation_at_points, matrix_block_intertwining, integer_matrix_height_bounds.integer_matrix_preimage_map_interaction]

theorem volume_scaling_by_finrank_number_field_moment_matrix_3 (S : B.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (extend_submodule_to_product valuation_frame_bundle e S) =
    2 * (finrank ℚ F : ℝ) * finite_strict_complete_distance.log_cubed_bound S := by
  have h := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) (adelic_structure.sub_equiv_congr (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S))
  rw [bottom_submodule_trivial, inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero, finite_strict_complete_distance.entropy_of_sum_add, valuation_frame_bundle.st.log_cubed_bound,
    Fintype.card_fin] at h
  rw [extend_submodule_to_product, adelic_structure.mapped_sub, ← h]
  ring

theorem transfer_preserves_finite_index {S : B.M.Sub ι} (hS : B.sub_module_closure_inductive S) : A.sub_module_closure_inductive (extend_submodule_to_product valuation_frame_bundle e S) :=
  adelic_structure.vanishing_map_forward _ (adelic_structure.vanishing_product (valuation_frame_bundle.word ι S hS) (valuation_frame_bundle.word ι S hS))

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
