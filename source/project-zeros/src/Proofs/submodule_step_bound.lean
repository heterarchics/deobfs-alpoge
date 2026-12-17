module
public import Proofs.mapped_step_submodule
public import Proofs.cocycle_truncation
public import Proofs.step_filtration_foundations
public import Proofs.complete_metric_smul_module

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.bottom_submodule_matrix_step_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem bottom_submodule_step_bound (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).preimage_2 (trunc K n q) ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at hx
  rw [step_shift, pi_mem_iff_forall]
  intro j
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier]
    exact Submodule.mem_top
  · rw [if_neg hj, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [mulVec_apply_x] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem matrix_basis_map_bound (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (opaque_X_property_from_group_data : i ≤ n) (hnq : n ≤ q) :
    (𝔟.truncation_submodule g i).map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.truncation_submodule g q ⊔ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) := by
  rw [cocycle_rotation_degree_bounds.equiv_basis_action_eq 𝔟 hg, cocycle_rotation_degree_bounds.equiv_basis_action_eq 𝔟 hg]
  have h1 : (cocycle_rotation_degree_bounds.sup_truncation_submodule (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) i).map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i n) ≤
      cocycle_rotation_degree_bounds.sup_truncation_submodule (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) n := by
    have h := cocycle_rotation_degree_bounds.map_trunc_bound (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i q = poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i n :=
    cocycle_rotation_degree_bounds.trunc_mul_trunc_poly (by rw [natDegree_X_pow]; omega) n
  have h3 : ((cocycle_rotation_degree_bounds.sup_truncation_submodule (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) i).map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (cocycle_rotation_degree_bounds.sup_truncation_submodule (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) q).map (trunc K n q) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h2, cocycle_rotation_degree_bounds.trunc_map_compatibility _ hnq]
    exact h1
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq] at h3
  exact h3.trans (sup_le_sup_left (bottom_submodule_step_bound n q) _)

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.bottom_submodule_matrix_step_bounds
