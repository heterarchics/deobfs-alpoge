module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.eigenvalue_disjointness

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem eval_truncated_series_formula (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.mk_word (single_embedding_indicator τ i F) τ' k μ =
      if τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k < F then (E.union_of_sets_for_block i).indicator 1 μ else 0 := by
  unfold main_structure_spectral_character_approximation.mk_word single_embedding_indicator
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.alg_closure_zmod_p_unitary_approximation_setup
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem truncation_reduces_evaluation (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.mk_word (single_embedding_indicator τ i (f τ i)) τ' k μ ≤ E.mk_word f τ' k μ := by
  rw [eval_truncated_series_formula]
  by_cases hc : τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold main_structure_spectral_character_approximation.mk_word
    calc (E.union_of_sets_for_block i).indicator 1 μ
        = (fun j => if k < f τ j then (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem truncation_preserves_approximation_truncation_and_approximation_bounds (E : main_structure_spectral_character_approximation L) {m : ℕ} {f : quotient_valid_sections L} (h : bounded_measurable_function.is_pull_family E.g m (E.mk_word f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : bounded_measurable_function.is_pull_family E.g m (E.mk_word (single_embedding_indicator τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := truncation_reduces_evaluation E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k < f τ i
    · have hf : E.mk_word (single_embedding_indicator τ i (f τ i)) τ' k = (E.union_of_sets_for_block i).indicator 1 :=
        funext fun μ => by rw [eval_truncated_series_formula, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (eigenvalue_support_properties.eigenvalues_measurable E i)
    · have hf : E.mk_word (single_embedding_indicator τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [eval_truncated_series_formula, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [eval_truncated_series_formula, eval_truncated_series_formula]
    by_cases h2 : τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [eval_truncated_series_formula, eval_truncated_series_formula]
    by_cases hc : τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.index_block i
      · simp [Set.indicator_of_mem ((eigenvalue_support_properties.eigenvalue_membership_iff_index_membership E hμ).2 hti),
          Set.indicator_of_mem ((eigenvalue_support_properties.eigenvalue_membership_iff_index_membership E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((eigenvalue_support_properties.eigenvalue_membership_iff_index_membership E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((eigenvalue_support_properties.eigenvalue_membership_iff_index_membership E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [eval_truncated_series_formula]
    by_cases hc : τ' = τ ∧ i < E.alg_closure_zmod_p_unitary_approximation_setup ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (eigenvalue_support_properties.index_bounded_by_K E ht hc.2.1) hμt
    · rw [if_neg hc]

end spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds

end
