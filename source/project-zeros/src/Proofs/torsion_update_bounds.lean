module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.structured_embedding_approximation
open spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem update_adds_indicator_at_index {F F' : quotient_valid_sections L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.alg_closure_zmod_p_unitary_approximation_setup)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.mk_word F' τ k μ = E.mk_word F τ k μ + if k = F τ j₁ then (E.union_of_sets_for_block j₁).indicator 1 μ else 0 := by
  subst hF
  unfold main_structure_spectral_character_approximation.mk_word
  have hsum : (∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if j = j₁ then
      (if k = F τ j₁ then (E.union_of_sets_for_block j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.union_of_sets_for_block j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases j_eq_j_prime : j = j₁
  · subst j_eq_j_prime
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne j_eq_j_prime, if_neg j_eq_j_prime, add_zero]

theorem update_invariant_under_different_automorphism {F F' : quotient_valid_sections L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.mk_word F' τ' = E.mk_word F τ' := by
  subst hF
  funext k μ
  unfold main_structure_spectral_character_approximation.mk_word
  rw [Function.update_of_ne h]

theorem update_function_inequality {F F' : quotient_valid_sections L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.alg_closure_zmod_p_unitary_approximation_setup)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.mk_word F τ k μ ≤ E.mk_word F' τ k μ ∧ E.mk_word F' τ (k + 1) μ ≤ E.mk_word F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [update_adds_indicator_at_index E hj hF]
    exact le_self_add
  · subst hF
    unfold main_structure_spectral_character_approximation.mk_word
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases j_eq_j_prime : j = j₁
    · subst j_eq_j_prime
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne j_eq_j_prime]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem update_difference_membership {F F' : quotient_valid_sections L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.alg_closure_zmod_p_unitary_approximation_setup)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.mk_word F' τ k μ : ℝ) - E.mk_word F τ k μ ≠ 0) :
    μ ∈ E.union_of_sets_for_block j₁ ∧ (E.mk_word F' τ k μ : ℝ) - E.mk_word F τ k μ = 1 := by
  rw [update_adds_indicator_at_index E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.union_of_sets_for_block j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem mu_in_interval_bounds {j : ℕ} {μ : ℝ} (h : μ ∈ E.union_of_sets_for_block j) :
    E.exponential_threshold_diophantine_approximation_main_10 j ≤ μ ∧ μ ≤ E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have j_plus_one_le_t : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right j_plus_one_le_t hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10 main_structure_spectral_character_approximation.eta_times_n1_minus_one
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end spectral_character_approximation.structured_embedding_approximation

end
