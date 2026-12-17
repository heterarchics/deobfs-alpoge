module

public import Proofs.index_restriction_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

theorem orthogonality_outside_finset (m : ℕ) (v : weight_function_type L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : automorphism_family_distance m (E.weighted_step_function (restrict_triple_to_finset E v A)) (E.weighted_step_function (E.fiber_restriction v V)) = 0 := by
  classical
  have bound_second : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.pairing_map i → μ ∈ E.g.pairing_map i' → False := by
    intro i i' h μ hμ hμ'
    simp only [Parameters.pairing_map, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.h_eta_pos_4.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.beta_pos_x.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.union_of_sets_for_block j → μ ∈ E.union_of_sets_for_block j' → False := by
    intro j j' j_eq_j_prime μ hμ hμ'
    simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', h_mu_neg⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact bound_second h μ hμt h_mu_neg
    · simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne j_eq_j_prime with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact bound_second h μ h_mu_neg hμt
  have existence_special_eigenvector : ∀ τ k μ, E.weighted_step_function (restrict_triple_to_finset E v A) τ k μ * E.weighted_step_function (E.fiber_restriction v V) τ k μ = 0 := by
    intro τ k μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, restrict_triple_to_finset, main_structure_spectral_character_approximation.fiber_restriction]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases j_eq_j_prime : j = j'
    · subst j_eq_j_prime
      by_cases hA : E.galois_action_shift (τ, j) ∈ A
      · have kernel_nonzero_2 : E.galois_action_shift (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [kernel_nonzero_2]
      · simp [hA]
    · by_cases hμ : μ ∈ E.union_of_sets_for_block j
      · by_cases hμ' : μ ∈ E.union_of_sets_for_block j'
        · exact (hdisj j_eq_j_prime μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold automorphism_family_distance weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.weighted_step_function (restrict_triple_to_finset E v A) τ k μ : ℝ) * (E.weighted_step_function (E.fiber_restriction v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, existence_special_eigenvector, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds

end
