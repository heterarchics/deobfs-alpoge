module

public import Proofs.binomial_coeff_matrix
public import Proofs.shear_matrix_node_polynomials
public import Proofs.submodule_lattice_operations_2
public import Proofs.truncated_binomial_matrix
public import Proofs.submodule_matrix_action
public import Proofs.submodule_matrix_rank_properties
public import Proofs.pi_map_submodule_rank

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem unipotent_matrix_inverse (c : ℤ) : (matrix_map_int_to_ring ℚ (foldr_update c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [foldr_update, matrix_map_int_to_ring, Matrix.mul_apply, Fin.sum_univ_two]

theorem unipotent_matrix_power_polynomial_coefficient_matrix_and_unipotent (c : ℤ) (e : ℕ) : matrix_from_poly_coeffs !![1, (c : ℚ); 0, 1] e = matrix_map_int_to_ring ℚ (binomial_power_matrix c e) := by
  ext m n
  rw [eisenstein_lattice_construction.upper_triangular_matrix_entry_formula]
  simp [binomial_power_matrix, matrix_map_int_to_ring]

theorem unipotent_action_truncation {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    base_tag_true W (matrix_map_int_to_ring ℚ (binomial_power_matrix c N)) y (Fin.castLE hd m) =
      base_tag_true W (matrix_map_int_to_ring ℚ (binomial_power_matrix c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [entropy_decomposition_determinant.mulVec_apply_x, entropy_decomposition_determinant.mulVec_apply_x,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [binomial_power_matrix, matrix_map_int_to_ring]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem unipotent_action_vanishes {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    base_tag_true W (matrix_map_int_to_ring ℚ (binomial_power_matrix c N)) y m = 0 := by
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [binomial_power_matrix, matrix_map_int_to_ring, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem mem_D_basis_iff_existence (E : bounded_matrix_family A k) (node : Fin k → ℤ) (hg : ∀ v, E.parameterized_level_map v = foldr_update (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.step_infimum_submodule e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => base_tag_true A.M.W (matrix_map_int_to_ring ℚ (binomial_power_matrix (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [eisenstein_lattice_construction.decomposition_eval_eq_infimum, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.mem_iinf_iff]
  refine forall_congr' fun v => ?_
  rw [eisenstein_lattice_construction.slope_at_prime, matrix_step_filtration_foundations.step_data_invariance_submodule.submodule_map_inverse_relation (E.det v), matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, eisenstein_lattice_construction.galois_equivariance_basis_repr,
    matrix_step_filtration_foundations.pi_mem_iff_forall, hR v, E.cast v, hg v, unipotent_matrix_inverse, unipotent_matrix_power_polynomial_coefficient_matrix_and_unipotent]

theorem membership_truncation_equiv (E : bounded_matrix_family A k) (node : Fin k → ℤ) (hg : ∀ v, E.parameterized_level_map v = foldr_update (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.step_infimum_submodule N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.step_infimum_submodule (d + 1)).1 := by
  rw [mem_D_basis_iff_existence E node hg hR, mem_D_basis_iff_existence E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [unipotent_action_truncation _ hd y hy] at hm
  · by_cases h_half_dim : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← unipotent_action_truncation _ hd y hy] at hm
      exact hm
    · rw [unipotent_action_vanishes _ y hy m (by omega)]
      exact zero_mem _


end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent
