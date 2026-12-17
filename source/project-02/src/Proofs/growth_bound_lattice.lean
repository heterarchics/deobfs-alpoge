module
public import Proofs.local_height_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

theorem growth_bound_under_hypotheses_growth_bounds_and_log_bound_properties (hL : main_hypotheses_bundle_main_approximation_theorem) (h_extra_46 : property_existence) (h_growth_conditions : ampleness_implies_effective_property) (h_dual_derivations : dual_basis_prop)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : distance_completeness.log_bounded_on_divisor_complement)
    (h_intro_72 : proper_closed_generic_point_regularity) (symplectic_faithful : ideal_sheaf_finite_support_statement) (h_log_bounded : geometric_height_bound_statements.log_bounded_on_divisor_complement) {G₀ : ℕ → ℕ}
    (h_dichotomy_2 : simplified_dichotomy G₀) {G : ℕ → ℕ} (h : height_inequality_with_specific_error G) : manin_height_bound_main_geometric_height_bound_statements_2 := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := inverse_bounded (e := shifted_bound_function_algebraic_independence_bounding G) (err := fun g d L ↦ L + G (g + d)) hL h_extra_46 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended
    h_adjoin_norm_bound log_bounded h_intro_72 symplectic_faithful h_log_bounded h_dichotomy_2 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_combined_conditions⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (shifted_bound_function_algebraic_independence_bounding G g))
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound_2 h_2l_le_w ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_combined_conditions def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound_2 h_2l_le_w
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have total_coeff_degree : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have aeval_in_ring : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree)
  have h_comap_aeval : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) aeval_in_ring
  have hbound := hC F P hP (Finset.mem_image_of_mem _ aeval_in_ring) T j
  have gauss_valuation_on_polynomials : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast h_comap_aeval
  simp only [add_div] at hbound
  unfold discriminant_ratio_log
  linarith

theorem growth_bound_variant (hL : main_hypotheses_bundle_main_approximation_theorem) (h_extra_46 : property_existence) (h_growth_conditions : ampleness_implies_effective_property)
    (h_dual_derivations : dual_basis_prop) (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2)
    (log_bounded : distance_completeness.log_bounded_on_divisor_complement) (h_intro_72 : proper_closed_generic_point_regularity) (symplectic_faithful : ideal_sheaf_finite_support_statement)
    (h_log_bounded : geometric_height_bound_statements.log_bounded_on_divisor_complement) {G₀ : ℕ → ℕ} (h_dichotomy_2 : simplified_dichotomy G₀) {G : ℕ → ℕ}
    (h : height_inequality_with_multiplicative_error G) : manin_mumford_condition_with_log_discriminant_geometric_height_bound_statements_2 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := inverse_bounded hL h_extra_46 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_72 symplectic_faithful h_log_bounded h_dichotomy_2 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_combined_conditions⟩ := hg {G g}
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound_2 h_2l_le_w r ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_combined_conditions def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound_2 h_2l_le_w
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_g_bound_4 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_comap_aeval : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_g_bound_4))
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
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * lambda_slope.log_height_with_one P + C := key
    _ ≤ ε * lambda_slope.log_height_with_one P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements

theorem opaque_conclusion_geometric_height_bound_statements : lift_implies_pair_of_implications :=
  fun hL h_extra_46 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_72 symplectic_faithful h_log_bounded _ h_dichotomy_2 _ ↦
    ⟨lift_implies_pair_of_implications.growth_bound_under_hypotheses_growth_bounds_and_log_bound_properties hL h_extra_46 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_72 symplectic_faithful h_log_bounded h_dichotomy_2,
      lift_implies_pair_of_implications.growth_bound_variant hL h_extra_46 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_72 symplectic_faithful h_log_bounded
        h_dichotomy_2⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
