import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system

theorem implication_chain_holds_algebraic_height_and_house_bound : diophantine_implication_chain_algebraic_height_and_house_bound := by
  intro h_mem_4 h_bound_32 h_intro_var h_last_intro_2 h_intro_var_11 F _ _ r hr X h_log_height_nonneg_3 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, span_2, valuation_add_bound_valuation_component_power_bounds, tower_function_growth_tower_construction, hnc, hgcd⟩ := h_mem_4 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero h_log_height_nonneg_3 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have h_div : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have delta_bound_hypothesis := h_bound_32 F a c ha hc hb
  rw [h_div] at delta_bound_hypothesis
  obtain ⟨twisted_action_on_triple, weight_level_equals_N, a₂, hna, h_idempotent_comm, idempotent_commutes_with_a, h_idempotent_prop, h_idempotent_comm_2⟩ := h_intro_var F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, uniform_quadratic_bound, matrix_dim, h_quadratic_bound, h_quadratic_bound_2⟩ := h_intro_var F r hr (c - a) hb
  obtain ⟨nonunit_shift_preserves_nonunit, h_nonunit_shift, c₂, nonunit_shift_result, bound_integral_scaling, e_map_i_idempotent, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩ := h_intro_var F r hr c hc
  obtain ⟨ζ, α, property_B_monotone_in_R, hsa, eα, na1, na2, h_property_b_result⟩ := h_last_intro_2 F r (by omega) a ha
  obtain ⟨ξ, β, valuation_sub_le_valuation_derivation_core, quadratic_form_bound_by_rank, eβ, h_quad_bound_2, h_last_component_4, h_final_bound_2⟩ := h_last_intro_2 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, log_m0_bound, house_bound⟩ := h_intro_var_11 F a c hc
  refine ⟨⟨a, c, twisted_action_on_triple, ub, nonunit_shift_preserves_nonunit, weight_level_equals_N, nb, h_nonunit_shift, a₂, b₂, c₂, ζ, α, ξ, β, property_B_monotone_in_R, valuation_sub_le_valuation_derivation_core, s₀, t₀, M₀,
    idempotent_commutes_with_a, matrix_dim, e_map_i_idempotent, eα, eβ, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hc, ⟨hna, hnb, nonunit_shift_result, hsa, quadratic_form_bound_by_rank, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      span_2 := span_2
      valuation_add_bound_valuation_component_power_bounds := valuation_add_bound_valuation_component_power_bounds
      tower_function_growth_tower_construction := tower_function_growth_tower_construction
      implies_E := hnc
      gcd := hgcd
      max_distance := by linarith
      property_B_monotone_in_R := ⟨h_idempotent_comm, h_idempotent_prop, h_idempotent_comm_2⟩
      valuation_sub_le_valuation_derivation_core := ⟨uniform_quadratic_bound, h_quadratic_bound, h_quadratic_bound_2⟩
      sc := ⟨bound_integral_scaling, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩
      aux_bound := ⟨na1, na2, h_property_b_result⟩
      aux_bound_height_house := ⟨h_quad_bound_2, h_last_component_4, h_final_bound_2⟩
      log_m0_bound := log_m0_bound
      house_bound := house_bound }

end bounded_height_framework.F
