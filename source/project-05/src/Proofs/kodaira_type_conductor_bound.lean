module

public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma vanishing_tate_orbit_implies_vanishing_invariant {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : reduction_level v W = 0) : kodaira_type_indicator v W = 0 := by
  simp [kodaira_type_indicator, h]

private lemma bounded_by_two_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    kodaira_type_indicator v W ≤ 2 := by
  unfold kodaira_type_indicator
  split_ifs <;> norm_num

private lemma conductor_bound_by_finite_sum {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, reduction_level v W = 0) :
    conductor_height_valuation_height_bounds_5 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold conductor_height_valuation_height_bounds_5
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bounded_by_two_valuation_height_bounds_5 v W)
      (log_natCast_nonneg _)
  · intro v boolean_component_weight
    by_contra h_mem_set_4
    exact boolean_component_weight (by simp [vanishing_tate_orbit_implies_vanishing_invariant (hS v h_mem_set_4)])

theorem computable_binary_construction_implies_property : computable_binary_implies_property_via_construction := by
  intro A hH d F _ _ hd S W hΔ hS
  have left_kernel_of_one_minus_eps := hH d 0 F hd W hΔ
  have arithmetic_eq : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [arithmetic_eq] at left_kernel_of_one_minus_eps
  have hT := conductor_bound_by_finite_sum hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((helper_A_base_case A d : ℕ) : ℝ) = (helper_A_seven_times_plus_twelve A d 0 : ℝ) := rfl
  have h7 : 7 * conductor_height_valuation_height_bounds_5 W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * conductor_height_valuation_height_bounds_5 W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end valuation_height_bounds_4
