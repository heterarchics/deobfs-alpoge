module

public import Proofs.lattice_sieve_indicator
public import Proofs.lattice_sieve_main

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem existence_of_structures_with_properties {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + uniform_zero_bound ≤ g.K) (h_s_q_le_eta : zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q) (hsq : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a →
      (∀ j μ, a j μ ≤ indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q'' a)) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc Q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q' a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = 0 := by
      unfold indicator_sum_over_window
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have height_zero_one_bound_2 := (indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases height_zero_one_bound_2 j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i := by
    intro j μ kernel_nonzero_2
    have hs : indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ ≠ 0 := by
      intro h0
      exact kernel_nonzero_2 (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold indicator_sum_over_window at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨h_move_eq_2, hQ⟩ := h_s_q_le_eta a hst hon h1 hsupp
  exact ⟨h_move_eq_2, hQ, (hsq a hst hon h1 hsupp).2⟩

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds
