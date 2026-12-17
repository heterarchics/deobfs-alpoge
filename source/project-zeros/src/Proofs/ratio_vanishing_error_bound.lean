module

public import Proofs.filtration_partial_truncation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ratio_identity_zero_vanishing_error_bound {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) :
    automorphism_family_distance F.m' (E.weighted_step_function F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have scaled_indicator_disjoint : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.pairing_map s) (E.g.pairing_map t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.pairing_map s) (E.g.pairing_map t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Parameters.pairing_map, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.beta_pos_x.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.h_eta_pos_4.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have h_disjoint_3 : ∀ a b : ℕ, a ≠ b → Disjoint (E.union_of_sets_for_block a) (E.union_of_sets_for_block b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.union_of_sets_for_block a) (E.union_of_sets_for_block b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := hy
      simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (scaled_indicator_disjoint s t h2.ne) hxs specialization_transfer_preservation_polynomial_evaluation_and_n
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.union_of_sets_for_block F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.beta_pos_x (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.union_of_sets_for_block F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have h_scaled_integral : ∀ t : ℕ, ∫ μ in E.g.pairing_map t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.beta_pos_x (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.beta_pos_x (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.beta_pos_x.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.h_eta_pos_4]
    rw [Parameters.pairing_map, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.beta_pos_x.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have h_integral_mu : ∫ μ in E.union_of_sets_for_block F.i, μ⁻¹ = E.eta_times_n1_minus_one := by
    rw [main_structure_spectral_character_approximation.union_of_sets_for_block, integral_biUnion_finset (s := fun t => E.g.pairing_map t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [h_scaled_integral, Finset.sum_const, main_structure_spectral_character_approximation.index_block, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.h_n1_lower_bound; omega), Nat.cast_one, main_structure_spectral_character_approximation.eta_times_n1_minus_one]
    · intro s _ t _ hst
      exact scaled_indicator_disjoint s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.beta_pos_x (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have reduce_polynomial_identity_to_S : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.alpha_gap_condition j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.beta_pos_x.le (by linarith [E.sc.sc_T_lower_bound])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.alpha_vanishes k hk]
    · have h := antitone_nat_of_succ_le reduce_polynomial_identity_to_S (le_of_lt (not_le.mp hk))
      rw [F.alpha_vanishes F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.union_of_sets_for_block F.i → E.weighted_step_function F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [main_structure_spectral_character_approximation.weighted_step_function]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.union_of_sets_for_block j := fun h => Set.disjoint_left.mp (h_disjoint_3 F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.relfinrank_bounded_by_prime) h
  have log_height_bound : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.weighted_step_function F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.eta_times_n1_minus_one * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have existence_special_eigenvector : ∀ μ, ((E.weighted_step_function F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.union_of_sets_for_block F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.union_of_sets_for_block F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, main_structure_spectral_character_approximation.single_automorphism_measure, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, main_structure_spectral_character_approximation.single_automorphism_measure, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ existence_special_eigenvector), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, h_integral_mu]
    ring
  have h_sum_rewrite : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.alpha_vanishes k (by simpa using hk), zero_mul]
  unfold automorphism_family_distance weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => log_height_bound k, ← Finset.sum_div, ← Finset.mul_sum,
      main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.γ, h_sum_rewrite]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, main_structure_spectral_character_approximation.single_automorphism_measure, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound

end
