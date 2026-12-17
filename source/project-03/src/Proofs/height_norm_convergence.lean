module
public import Proofs.height_norm_convergence_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness smooth_proper_scheme_over_field

theorem main_convergence_theorem_height_norm_convergence_estimate (hL : is_valuation_ring) (h_extra_27 : variety_covering_property) (h_growth_conditions : ampleness_implies_effective_property) (h_dual_derivations : derivations_existence_statement)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : log_bounded_on_divisor_complement)
    (h_intro_51 : proper_closed_generic_point_regularity) {G₀ : ℕ → ℕ} (h_dichotomy_2 : simplified_dichotomy G₀) {G : ℕ → ℕ} (h : estimate_multiplicative_error G) : height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := uniform_bound_exists_multivariable_power_series_bounds hL h_extra_27 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_51 h_dichotomy_2 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_combined_conditions⟩ := hg {G g}
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope discr_log_bound_height_bound_monomial_system h_main_goal inverse_in_a_prime h_log_d_le_e r => ?_⟩
  obtain ⟨C, hC⟩ := h_combined_conditions def_index_map lambda_slope discr_log_bound_height_bound_monomial_system h_main_goal inverse_in_a_prime h_log_d_le_e
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_g_bound_2 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_comap_aeval : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_g_bound_2))
  have l_pos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have h_sum_bound_4 : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h_comap_aeval (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have index_membership : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * lambda_slope.bounded_level_bound P + C := key
    _ ≤ ε * lambda_slope.bounded_level_bound P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
