module
public import Proofs.mapped_step_submodule
public import Proofs.submodule_lattice_operations_2
public import Proofs.complete_metric_smul_module
public import Proofs.pi_map_submodule_rank
public import Proofs.step_filtration_foundations

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.submodule_map_step_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem map_submodule_bound {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) e q) ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (k : ℝ) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, -, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  rw [step_shift, pi_mem_iff_forall]
  intro j
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [mulVec_apply_x]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.submodule_map_step_bound
