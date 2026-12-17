module
public import Proofs.mollifier_step_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem le_one_additive_combinatorics_sieve (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : sigma_reindexed_sum j I m μ ≤ 1 := by
  unfold sigma_reindexed_sum
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem cone_ball {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : decreasing_truncated_sequence_prop n (sigma_reindexed_sum j I) := by
  refine ⟨fun m => ?_, ⟨1, le_one_additive_combinatorics_sieve j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold sigma_reindexed_sum
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold sigma_reindexed_sum
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [sigma_reindexed_sum, ite_eq_right_iff]
    intro h
    omega

theorem zero_eq_zero_additive_combinatorics_sieve (I : Set ℝ) : sigma_reindexed_sum 0 I = 0 := by
  funext m
  simp [sigma_reindexed_sum]

end additive_combinatorics_sieve
