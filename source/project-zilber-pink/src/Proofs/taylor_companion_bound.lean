module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem le_one_additive_combinatorics_sieve (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : extract_fin_option j I m μ ≤ 1 := by
  unfold extract_fin_option
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem cone_ball {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : decreasing_truncated_sequence_prop n (extract_fin_option j I) := by
  refine ⟨fun m => ?_, ⟨1, le_one_additive_combinatorics_sieve j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold extract_fin_option
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold extract_fin_option
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [extract_fin_option, ite_eq_right_iff]
    intro h
    omega

theorem zero_eq_zero_additive_combinatorics_sieve (I : Set ℝ) : extract_fin_option 0 I = 0 := by
  funext m
  simp [extract_fin_option]

end additive_combinatorics_sieve
