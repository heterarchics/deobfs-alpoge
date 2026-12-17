module
public import Proofs.evaluation_subspace_matrix

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem step_preserves_bounded (y : h.W.M.F) {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (b : ℕ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y.is_rat_trunc (b : ℝ≥0)) b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast]
    have hca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
    by_cases h1 : a ≤ -(b : ℝ)
    · have h2 : ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := by
        have : ⌈a⌉ ≤ -(b : ℤ) := Int.ceil_le.2 (by push_cast; exact h1)
        exact_mod_cast this
      simp [h1, h2]
    · have h4 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := not_le.2 (by have := not_le.1 h1; linarith)
      by_cases h3 : a ≤ (b : ℝ)
      · have h5 : ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := by
          have : ⌈a⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by push_cast; exact h3)
          exact_mod_cast this
        simp [h1, h3, h4, h5, hy.1 a]
      · have h5 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := not_le.2 (by have := not_le.1 h3; linarith)
        simp [h1, h3, h4, h5]
  · simp [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    simp only [NNReal.coe_natCast]
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 (by linarith))]

theorem operation_preserves_property_measure_step_function (y : h.W.M.F) (hy : h.finite_step_range_condition y) (c : ℝ≥0) : h.finite_step_range_condition (y.is_rat_trunc c) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ((hy.1.insert ⊤).insert ⊥).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · simp
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen h.W.top_in
    · exact hy.2 a
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function
