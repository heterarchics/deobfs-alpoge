module

public import Proofs.shear_matrix_equidistribution
public import Proofs.canonical_pair_filter_map
public import Proofs.uniform_random_var_equiv
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.step_factorization_order

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.covering_chain_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem existence_of_covering_chain {Γ : Type} [Fintype Γ] (X : product_finite_type → Γ) (hX : uniform_random_variable X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : matrix_step_filtration_foundations.pair_with_step_bound w.A.M, c.z = matrix_step_filtration_foundations.trunc_id_of_bounded R₀ (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ∧
      ∀ y : w.A.M.F, stabilizer_of_coloring X y → ∀ R : ℕ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) := by
  obtain ⟨B, hB⟩ := uniform_random_variable.exists_basis_x hX
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    have := partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B
    rwa [hB.top] at this
  have h_smooth_scale_invariant : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, h_weyl_norm⟩ := matrix_step_filtration_foundations.exists_step_function_coupling h_le_two_s_minus_t h_smooth_scale_invariant 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  · intro y hy R
    have y_hyp : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) y := by
      have := partition_block.predicate_implies_measure_equality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (stabilizer_of_coloring.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' y := fun a => h_weyl_norm _ (y_hyp a)
    have h_bound_104 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (t • y) := c.top_relation.mirror_smul_x hyc t
    have hst : isometry_step_approximation.step_factorization_property (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) (t • y) := by
      intro a
      simp only [matrix_step_filtration_foundations.trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.transitive_via c.top_relation h_bound_104

end spectral_character_approximation.covering_chain_existence
