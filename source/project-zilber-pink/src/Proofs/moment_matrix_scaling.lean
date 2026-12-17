import Proofs.coproduct_submodule_equiv
import Proofs.local_zeta_formula
import Proofs.log_determinant_degree

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

section Cut
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem sub_module_sum_prod_distrib_eq_number_field_moment_matrix_2 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (right_inclusion_matrix ι κ))) X = matroid_structure_entropy_decomposition_determinant_3.flat (matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n) X) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, block_matrix_lattice_determinant.matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_elim_zero, integer_matrix_height_bounds.mem_reindex_iff_comp]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem sub_module_sum_prod_distrib_eq_number_field_moment_matrix_3 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    matroid_structure_entropy_decomposition_determinant_3.g_S_bound (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (left_inclusion_matrix ι κ)) X = matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n) X) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ?_
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), integer_matrix_height_bounds.mem_reindex_iff_comp.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [block_matrix_lattice_determinant.matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_inl_reindex_eq_inl_comp]
  · rintro ⟨x, hx, rfl⟩
    rw [integer_matrix_height_bounds.mem_reindex_iff_comp] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [block_matrix_lattice_determinant.matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_inl_reindex_eq_inl_comp]
end Cut

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F} (valuation_frame_bundle : compatible_basis_structure (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem volume_scaling_by_finrank_number_field_moment_matrix_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.delta_i (scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t) (indicator_on_two_labels valuation_frame_bundle e S) = 2 * finrank ℚ F * B.delta_i t S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, l_function_integer_matrix_scaling, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, structure_tate_data.delta_i, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def admissible_family_scaled (d : entropy_structure A) (he : house_bound_for_basis e) : degree_function_axioms d B where
  deg S := d.deg (indicator_on_two_labels valuation_frame_bundle e S) / (2 * finrank ℚ F)
  summable t S hS := block_matrix_lattice_determinant.lattice_det_finite_for_expanded valuation_frame_bundle d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (transfer_preserves_finite_index valuation_frame_bundle e hS)) (by positivity)
  sum_submodule S S' hS hS' := by
    rw [coproduct_submodule_equiv, d.reindex _ _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (transfer_preserves_finite_index valuation_frame_bundle e hS) (transfer_preserves_finite_index valuation_frame_bundle e hS')),
      d.sum_submodule _ _ (transfer_preserves_finite_index valuation_frame_bundle e hS) (transfer_preserves_finite_index valuation_frame_bundle e hS'), add_div]
  reindex f S hS := by
    rw [equiv_map_submodule_commutes, d.reindex _ _ (transfer_preserves_finite_index valuation_frame_bundle e hS)]
  act g := fun S hS => by
    rw [equiv_commutes_with_group_action, d.act _ _ (transfer_preserves_finite_index valuation_frame_bundle e hS)]
  g_S_bound g S hS hg := by
    have hD := block_matrix_lattice_determinant.finrank_positive_block_matrix_lattice_determinant (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (integral_data F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.g_S_bound (scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) g) (indicator_on_two_labels valuation_frame_bundle e S) (transfer_preserves_finite_index valuation_frame_bundle e hS)
      (block_matrix_lattice_determinant.block_matrix_mulVec_injective_block_matrix_lattice_determinant hg)
    rw [← integer_matrix_map_submodule_commutes, block_matrix_lattice_determinant.block_matrix_invariant, block_matrix_lattice_determinant.height_scaled_matrix_eq_card_mul_height,
      volume_scaling_by_finrank_number_field_moment_matrix_2, transfer_scales_measure, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := block_matrix_lattice_determinant.finrank_positive_block_matrix_lattice_determinant (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := transfer_preserves_finite_index valuation_frame_bundle e hS
    have h := d.cut _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib _ _ (integral_data F))) hX)
    rw [d.reindex _ _ hX, block_matrix_lattice_determinant.sum_prod_distrib, volume_scaling_by_finrank_number_field_moment_matrix_2, ← sub_module_sum_prod_distrib_eq_number_field_moment_matrix_2,
      ← sub_module_sum_prod_distrib_eq_number_field_moment_matrix_3, ← comap_submodule_eq_transfer, ← integer_matrix_map_submodule_commutes] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  h_injective_mul_vec g S c hS hg hc := degree_comparison_under_matrix_map valuation_frame_bundle e d he g S c hS hg hc
  deg_ext_eq_deg U hU := by
    rw [equiv_extends_unit_submodule, integer_matrix_height_bounds.degree_subprod_eq_sum d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := block_matrix_lattice_determinant.finrank_positive_block_matrix_lattice_determinant (𝔽 := F)
    push_cast
    field_simp
    ring

theorem admissible_family_scaled_deg (d : entropy_structure A) (he : house_bound_for_basis e) (S : B.M.Sub ι) :
    (admissible_family_scaled valuation_frame_bundle e d he).deg S = d.deg (indicator_on_two_labels valuation_frame_bundle e S) / (2 * finrank ℚ F) :=
  rfl

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
