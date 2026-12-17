module

public import Proofs.pi_map_submodule_rank
public import Proofs.resultant_ring_map
public import Proofs.filtration_chain_maps
public import Proofs.trunc_coeff_matrix
public import Proofs.submodule_matrix_rank_properties
public import Proofs.coeff_vector_degree_bound
public import Proofs.submodule_matrix_action
public import Proofs.matrix_shift_submodule

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition

open entropy_decomposition_determinant

namespace product_polynomial_bounds

section subalgebra_extension_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sub_module_monotone_at_step {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection U e ≤ matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection U' e := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  simp only [matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection] at hx ⊢
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx ⊢
  exact fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (hU j) (hx j)

theorem matrix_sub_module_monotone_at_step (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime g U e ≤ matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime g U' e :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (sub_module_monotone_at_step hU e)

theorem invertible_matrix_sub_module_top {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x _
    simp only [matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection]
    rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
    intro j
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier]
    exact Submodule.mem_top
  show (matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection _ e).map (matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) = ⊤
  rw [hf, matrix_step_filtration_foundations.step_data_invariance_submodule.submodule_map_inverse_relation hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top]

theorem trivial_sub_module_at_step {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection U q = ⊥ := by
  apply le_bot_iff.mp
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  simp only [matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.bool_injection] at hx
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at this
  exact congrFun this ()

theorem matrix_sub_module_polynomial_bound {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_step_filtration_foundations.matrix_row_to_poly g 0 ^ m * Q) e e'') ≤ matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime g U e'' := by
  rw [← matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (matrix_step_filtration_foundations.matrix_row_to_poly g 0 ^ m) hQ e'', ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_top).trans ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, additive_combinatorics_sieve.matrix_shift_submodule_m_step hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, invertible_matrix_sub_module_top hg]

theorem upper_triangular_invertibility {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : base_tag_true M.W B x = 0) : x = 0 := by
  have det_bound_divisibility : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = base_tag_true M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B det_bound_divisibility, matrix_vec_mul_one]
    _ = 0 := by rw [tensor_action_mul, hx, map_zero]

theorem block_upper_triangular_invertibility {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, base_tag_true M.W (matrix_step_filtration_foundations.trunc_times_inverse (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, existence_of_differentiable_determinant_function⟩ := matrix_step_filtration_foundations.pairwise_distinct_eigenvalue_matrix_construction (M := M) g hg reduced_matrix_construction (fun _ => q) 0
  have left_kernel_of_one_minus_eps : base_tag_true M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      matrix_step_filtration_foundations.trunc_times_inverse (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [mulVec_apply_x, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ existence_of_differentiable_determinant_function (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mpr (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]; exact left_kernel_of_one_minus_eps))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [mulVec_apply_x]

end subalgebra_extension_existence

end product_polynomial_bounds

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition
