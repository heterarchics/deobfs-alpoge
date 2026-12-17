module

public import Proofs.abc_conjecture_fermat

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Height IsDedekindDomain NumberField Real Module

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
    by_contra h_mem_set
    exact boolean_component_weight (by simp [vanishing_tate_orbit_implies_vanishing_invariant (hS v h_mem_set)])

theorem conjecture_c_implies_finiteness_placeholder : j_invariant_bound_implies_finiteness := by
  intro left_kernel_of_one_minus_eps F _ _ S
  obtain ⟨A, hA⟩ := left_kernel_of_one_minus_eps 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (j_invariant_variant W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (j_invariant_variant W) / finrank ℚ F = ht (j_invariant_variant W) := rfl
    _ ≤ (6 + 1) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact conductor_bound_by_finite_sum hS

end valuation_height_bounds_4
