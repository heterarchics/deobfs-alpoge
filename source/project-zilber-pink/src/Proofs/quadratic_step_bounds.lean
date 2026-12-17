module
public import Proofs.cone_partition_bounds
public import Proofs.measurable_bounded_algebra
public import Proofs.cone_measurable_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.quadratic_bounds_and_sequence_property_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller additive_combinatorics_sieve.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem quadratic_bound_with_parameters_quadratic_bounds_and_sequence_property_preservation {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (height_of_finite_family_nonneg : 0 ≤ t) (h_norm_le_tau : t ≤ τ)
    (he : τ - t ≤ δ * μ) (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (h_left_kernel : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left h_norm_le_tau hu
  have h_mul_nonneg_4 : 0 ≤ u * t := mul_nonneg hu height_of_finite_family_nonneg
  have g_nonzero_tau : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ h_mul_nonneg_4 hut 2
  have hP0 : 0 ≤ P := by linarith
  have h_ramification_bound : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ h_delta_nonneg_3)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 h_ramification_bound 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul h_ramification_bound huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem square_preserves_property {f : ℝ → ℝ} (hf : measurable_bounded_integrals.measurable_bounded_measurable_bounded_integrals f) : measurable_bounded_integrals.measurable_bounded_measurable_bounded_integrals (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem interpolation_preserves_property_quadratic_bounds_and_sequence_property_preservation (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (h_div_le_self_3 : ∀ m μ, t m μ ≤ A m μ - C m μ) (t_zero_outside_support : ∀ m μ, μ ∉ support_interval p → t m μ = 0) (alternative_bound_from_bundle_holds : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : decreasing_truncated_sequence_prop n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨index_membership_2, ⟨theta_functoriality, hBC⟩, degree_upper_bound, h_shifted_threshold⟩ := hC
  obtain ⟨-, ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (index_membership_2 m).add (measurable_const.mul (htm m)), ⟨theta_functoriality + integral_element_in_integral_closure_valuation_integral_closure_convergence, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((h_div_le_self_3 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ support_interval p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (h_div_le_self_3 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [t_zero_outside_support _ _ hμ, mul_zero, add_zero]
      exact degree_upper_bound m μ
  · funext μ
    simp [h_shifted_threshold m hm, alternative_bound_from_bundle_holds m hm]

theorem bounded_measurable_gives_cone_condition {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncate_at_j
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold truncate_at_j
    split_ifs
    · exact hb μ
    · simp
  · unfold truncate_at_j
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold truncate_at_j
    simp [show ¬ i < j by omega]

theorem sieve_construction_is_valid [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ support_interval p
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, hB i μ]
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

end additive_combinatorics_sieve.quadratic_bounds_and_sequence_property_preservation
