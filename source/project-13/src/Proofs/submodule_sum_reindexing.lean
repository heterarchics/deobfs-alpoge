import Proofs.submodule_block_diagonal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem inl_index_reindexing (f : ι → ι') (y : ι' × integral_data F → W)
    (a : ι × Fin (finrank ℚ F)) :
    base_tag_true W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι')) y (Sum.inl (f a.1, a.2)) =
      base_tag_true W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [mulVec_apply_x, matrix_map_int_to_ring, Matrix.map_apply, repr_matrix_inverse, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem inr_index_reindexing (f : ι → ι') (y : ι' × integral_data F → W)
    (a : ι × Fin (finrank ℚ F)) :
    base_tag_true W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι')) y (Sum.inr (f a.1, a.2)) =
      base_tag_true W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [mulVec_apply_x, matrix_map_int_to_ring, Matrix.map_apply, repr_matrix_inverse, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem submodule_map_eq_comap_sum {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι)) Z =
        matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι)) Z := by
  classical
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (by rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_left, integer_matrix_height_bounds.map_matrix_one_is_one])
    (by rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_right, integer_matrix_height_bounds.map_matrix_one_is_one]) Z

end Helpers

private theorem constant_function_in_submodule {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => base_tag_true M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => base_tag_true M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [mulVec_apply_x, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F} (valuation_frame_bundle : structure_with_basis_and_compatibility (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem submodule_sum_decomposition (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    extend_submodule_to_product valuation_frame_bundle e (S.Sub_sum S' : B.M.Sub (ι ⊕ κ)) =
      adelic_structure.bounded_equiv (Equiv.sumProdDistrib ι κ (integral_data F)).symm
          (adelic_structure.sub_equiv_congr (extend_submodule_to_product valuation_frame_bundle e S) (extend_submodule_to_product valuation_frame_bundle e S')) := by
  unfold extend_submodule_to_product
  rw [block_matrix_lattice_determinant.e_decompose_sum valuation_frame_bundle.st]
  dsimp only [adelic_structure.mapped_sub, adelic_structure.sub_equiv_congr]
  rw [submodule_map_eq_comap_sum, submodule_map_eq_comap_sum, submodule_map_eq_comap_sum]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun y => ?_
  rw [integer_matrix_height_bounds.mem_equiv_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap,
      matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup,
    matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, integer_matrix_height_bounds.mem_equiv_iff, integer_matrix_height_bounds.mem_equiv_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup,
        matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    inl_index_reindexing ω e (Sum.inl : ι → ι ⊕ κ),
        inl_index_reindexing ω e (Sum.inr : κ → ι ⊕ κ),
    inr_index_reindexing ω e (Sum.inl : ι → ι ⊕ κ),
        inr_index_reindexing ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem equiv_commutes_with_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : B.M.Sub ι) :
    extend_submodule_to_product valuation_frame_bundle e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (extend_submodule_to_product valuation_frame_bundle e S) := by
  unfold extend_submodule_to_product
  rw [valuation_frame_bundle.act, ← matrix_word_quotient_entropy.lattice_hom_preserves_direct_sum]
  exact ((A.act.hom g).graded_component_homomorphism_compat _ _).symm

theorem submodule_extension_unit (U : A.M.Sub Unit) : extend_submodule_to_product valuation_frame_bundle e (B.ext U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ :
    integral_data F => U := by
  classical
  unfold extend_submodule_to_product
  rw [valuation_frame_bundle.poly_eq_of_sum_type]
  dsimp only [adelic_structure.mapped_sub, adelic_structure.sub_equiv_congr]
  rw [submodule_map_eq_comap_sum]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun y => ?_
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => base_tag_true A.M.W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (repr_matrix_forward ω e Unit))
        (base_tag_true A.M.W (matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e Unit)) y) = y := by
      rw [matrix_apply_mul, ← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, matrix_inverse_left, integer_matrix_height_bounds.map_matrix_one_is_one, mulVec_one_x]
    rw [← hy]
    exact constant_function_in_submodule U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => constant_function_in_submodule U _ y hz (Sum.inl ((), q)),
      fun q => constant_function_in_submodule U _ y hz (Sum.inr ((), q))⟩

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
