module
public import Proofs.ideal_norm_log_sum

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

theorem counting_estimate_main (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (def_index_map lambda_slope exponential_growth_bound_height_bound_thue_siegel spec_inclusion_localization discr_log_bound_height_bound_monomial_system weighted_derivative_combination : theory_with_continuous_lub F → ℝ)
    (T : Finset (theory_with_continuous_lub F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : exponential_growth_bound_height_bound_thue_siegel.support.Finite) (hfA : spec_inclusion_localization.support.Finite) (hK : ∀ w, |def_index_map w - exponential_growth_bound_height_bound_thue_siegel w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |lambda_slope w - spec_inclusion_localization w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, discr_log_bound_height_bound_monomial_system w ≤ weighted_derivative_combination w + Real.log (w.bound N))
    (hB : (∑ᶠ w, exponential_growth_bound_height_bound_thue_siegel w) + ∑ w ∈ T, (weighted_derivative_combination w - w.place_weight_place_norm_weight_bound) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, spec_inclusion_localization w + E₀)
    (h_last_component_9 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, spec_inclusion_localization w) :
    (∑ᶠ w, def_index_map w) + ∑ w ∈ T, (discr_log_bound_height_bound_monomial_system w - w.place_weight_place_norm_weight_bound) ≤
      E₀ + ε * ∑ᶠ w, lambda_slope w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with hessian_def
  set L'' : ℝ := Real.log (N'' : ℕ) with h_log_def
  set S : ℝ := ∑ᶠ w, spec_inclusion_localization w with hS
  have l_pos : 0 ≤ L := Real.log_natCast_nonneg _
  have h_log_nonneg_6 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (approximate_sum_error_bound hL N def_index_map exponential_growth_bound_height_bound_thue_siegel hfK hK).2
  have hAs := (approximate_sum_error_bound hL N lambda_slope spec_inclusion_localization hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (discr_log_bound_height_bound_monomial_system w - w.place_weight_place_norm_weight_bound) ≤ ∑ w ∈ T, (weighted_derivative_combination w - w.place_weight_place_norm_weight_bound) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (discr_log_bound_height_bound_monomial_system w - w.place_weight_place_norm_weight_bound) ≤ ∑ w ∈ T, ((weighted_derivative_combination w - w.place_weight_place_norm_weight_bound) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [partial_ideal_norm_log_bound hL N T]
  have pure_shimura_hypothesis : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h_mem_filter_3 : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans h_last_component_9 h_mem_filter_3
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have h_eps_sum_bound : ε * S ≤ ε * ∑ᶠ w, lambda_slope w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, lambda_slope w + 2 * d * L by linarith) hε0.le]
  nlinarith

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
