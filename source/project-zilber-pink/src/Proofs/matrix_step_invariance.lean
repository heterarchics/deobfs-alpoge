module

public import Proofs.valuation_degree_subadditivity
public import Proofs.submodule_step_operator

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds basis_polynomial_construction

theorem matrix_injective_step_construction {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ isomorphism_data_affine_map_intertwining : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective isomorphism_data_affine_map_intertwining.mulVec ∧
      matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ isomorphism_data_affine_map_intertwining) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      matroid_structure_entropy_decomposition_determinant_3.g_S_bound isomorphism_data_affine_map_intertwining (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n e)
        (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        sub_infimum E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨block_matrix E s e, mulvec_injective_basis_polynomial_construction E h₀ he, matrix_power_divisibility E hk he, step_operator_advances E h₀ hW n he⟩

theorem sub_map_shift_invariance {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (sub_infimum E s (n + 1) (e + ∑ v, s v)) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℚ), (1 : ℚ)) e) (sub_infimum E s n e) := by
  have he0 : 0 < e := by omega
  have valuation_bound_submodule_2 : 0 < e + ∑ v, s v := by omega
  have hc := constructed_poly_coeff_zero_ne_zero E h₀ (s := s)
  apply le_antisymm
  · rw [← step_operator_advances E h₀ hW n he, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro z hz
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at hz
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, action_composition_group_action_height_bounds_2, matrix_determinant_decomposition, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [pair_eval_at_zero valuation_bound_submodule_2, polynomial_map_evaluation_at_zero _ he0 valuation_bound_submodule_2]
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨(product_polynomial_from_edges E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, pair_eval_at_zero he0]
      funext u
      simp
    · have hy := filtration_step_backward E hW n p ((matrix_step_filtration_foundations.pi_mem_iff_forall _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((basis_polynomial s e (pair_eval E) p).coeff 0) (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (submodule_containment E h₀ hW n he) hy)
      rw [pair_eval_at_zero valuation_bound_submodule_2]
      convert hm using 1
      funext u
      simp [coeff_scalar_family]
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
    have h1 := hx
    rw [← sub_shift_identity E s n e] at h1
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨((product_polynomial_from_edges E s).coeff 0)⁻¹ • multiplicative_action_instance A.M.W (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 h1), ?_⟩
    rw [map_smul, pair_eval_at_zero valuation_bound_submodule_2, pair_eval_at_zero he0, polynomial_map_evaluation_at_zero _ he0 valuation_bound_submodule_2]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end additive_combinatorics_sieve
