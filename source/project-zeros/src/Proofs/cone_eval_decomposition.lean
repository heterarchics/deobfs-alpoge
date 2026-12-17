module
public import Proofs.cone_weighted_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem cone_sum_decomposition_cone_integral_bounds {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then combined_subspace V else if j = m then t • combined_subspace V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), cone_weighted_sum_def U γ m μ + t * cone_weighted_sum_def U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then cone_weighted_sum_def U γ m μ else 0) + (if i = m then t * cone_weighted_sum_def U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, cone_weighted_sum_def]
    · by_cases h2 : i = m
      · subst h2
        simp [cone_weighted_sum_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [cone_weighted_sum_def, hγ i this]

theorem cone_eval_recursive_step_a (H : cone_structure_cone_integral_bounds N n a c U ω) (i : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (cone_normalized_defect N n ω) q.1 q.2 • additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_split_complement (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((cone_corrected_weight N n a c U (cone_normalized_defect N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (cone_normalized_defect N n ω) m = 0 := fun m hm => by
    funext i'
    simp [cone_normalized_defect, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    have hs := cone_sum_decomposition_cone_integral_bounds (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => cone_split_complement V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [cone_split_complement])
    rw [hs]
    have hr := (cone_partial_sum_identity H hμ i).2
    have h_card_bound_65 := cone_scaling_identity_cone_integral_bounds H i hμ
    have h_bounded_dep_2 : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := two_over_card_lt_one N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h_bounded_dep_2]
    have imag_part_lower_bound : (1 - 2 * (N.card : ℝ)⁻¹) * (cone_weighted_sum_def U (cone_normalized_defect N n ω) i μ : ℝ) = (cone_defect_term N (a - c) i μ : ℝ) := by
      rw [← one_minus_two_over_card_cast N H.hk, ← NNReal.coe_mul, h_card_bound_65]
    rw [upper_bound_formula H i hμ, hr]
    unfold cone_threshold_value
    push_cast
    linear_combination (-1 : ℝ) * imag_part_lower_bound
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

theorem cone_eval_recursive_step_b (H : cone_structure_cone_integral_bounds N n a c U ω) (i : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (cone_normalized_defect N n ω) q.1 q.2 • additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_split_remainder (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((cone_corrected_weight N n a c U (cone_normalized_defect N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (cone_normalized_defect N n ω) m = 0 := fun m hm => by
    funext i'
    simp [cone_normalized_defect, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    have hs := cone_sum_decomposition_cone_integral_bounds (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => cone_split_remainder V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [cone_split_remainder])
    rw [hs]
    have e := cone_decomposition_cone_integral_bounds H hμ i
    unfold cone_cumulative_sum_def at e
    rw [← e]
    ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

theorem cone_eval_pair_sum_identity (H : cone_structure_cone_integral_bounds N n a c U ω) (i : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i) =
      ∑ v ∈ N, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [upper_bound_formula H i hμ, lower_bound_formula H i hμ]
    ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

end additive_combinatorics_sieve.Cone.cone_integral_bounds
