module
public import Proofs.height_norm_convergence_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.distance_completeness smooth_proper_scheme_over_field

theorem main_result_180 (hL : product_formula_axiom) (h_extra_37 : variety_covering_property) (h_growth_conditions_2 : ampleness_implies_effective_property) (h_dual_derivations : derivations_existence_statement)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : log_bounded_on_divisor_complement)
    (h_intro_73 : proper_closed_generic_point_regularity) {G₀ : ℕ → ℕ} (h_dichotomy_2 : simplified_dichotomy G₀) {G : ℕ → ℕ} (h : estimate_with_error_G G) : height_bound_with_degree_valuation_wronskian_derivation_main_2 := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := uniform_bound_exists_multivariable_power_series_bounds (e := shifted_bound_function_algebraic_independence_bounding G) (err := fun g d L ↦ L + G (g + d)) hL h_extra_37 h_growth_conditions_2 h_dual_derivations kahler_diff_rank height_with_unity_prepended
    h_adjoin_norm_bound log_bounded h_intro_73 h_dichotomy_2 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_combined_conditions⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (shifted_bound_function_algebraic_independence_bounding G g))
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope discr_log_bound_height_bound_monomial_system h_main_goal inverse_in_a_prime h_log_d_le_e ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_combined_conditions def_index_map lambda_slope discr_log_bound_height_bound_monomial_system h_main_goal inverse_in_a_prime h_log_d_le_e
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have total_coeff_degree : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have aeval_in_ring_2 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree)
  have h_comap_aeval : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) aeval_in_ring_2
  have hbound := hC F P hP (Finset.mem_image_of_mem _ aeval_in_ring_2) T j
  have log_height_division_bound : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast h_comap_aeval
  simp only [add_div] at hbound
  unfold discriminant_ratio_log
  linarith

end bounded_height_framework_2.distance_completeness.height_norm_convergence_estimate
