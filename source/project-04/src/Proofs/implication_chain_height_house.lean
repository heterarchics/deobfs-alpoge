import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.number_field_data

theorem implication_chain_holds_algebraic_height_and_house_bound : diophantine_implication_chain_algebraic_height_and_house_bound := by
  intro h_mem_4 h_bound_50 h_intro_var_2 h_last_intro_3 h_intro_var_24 F _ _ r hr X h_log_height_nonneg_3 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, span_2, mul_e2_eq_self, tower_bound_intermediate, hnc, hgcd⟩ := h_mem_4 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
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
  have delta_bound_hypothesis := h_bound_50 F a c ha hc hb
  rw [h_div] at delta_bound_hypothesis
  obtain ⟨twisted_action_on_triple, le_add_dup, a₂, hna, h_idempotent_comm, idempotent_commutes_with_a, h_idempotent_prop, h_idempotent_comm_2⟩ := h_intro_var_2 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, uniform_quadratic_bound, matrix_dim, h_quadratic_bound, h_quadratic_bound_3⟩ := h_intro_var_2 F r hr (c - a) hb
  obtain ⟨filtered_submodule_divisor_conditions_and_filtered_submodules, h_nonunit_shift, c₂, nonunit_shift_result, bound_integral_scaling, eval_map_algebraMap_commutes_congruence_valuation_properties, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩ := h_intro_var_2 F r hr c hc
  obtain ⟨ζ, α, sum_derivations_apply_distributes, hsa, eα, na1, na2, h_property_b_result⟩ := h_last_intro_3 F r (by omega) a ha
  obtain ⟨ξ, β, eval_sum_poly, quadratic_form_bound_by_rank, eβ, h_quad_bound, h_last_component_13, h_final_bound_2⟩ := h_last_intro_3 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, log_m0_bound, house_bound_2⟩ := h_intro_var_24 F a c hc
  refine ⟨⟨a, c, twisted_action_on_triple, ub, filtered_submodule_divisor_conditions_and_filtered_submodules, le_add_dup, nb, h_nonunit_shift, a₂, b₂, c₂, ζ, α, ξ, β, sum_derivations_apply_distributes, eval_sum_poly, s₀, t₀, M₀,
    idempotent_commutes_with_a, matrix_dim, eval_map_algebraMap_commutes_congruence_valuation_properties, eα, eβ, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hc, ⟨hna, hnb, nonunit_shift_result, hsa, quadratic_form_bound_by_rank, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      span_2 := span_2
      mul_e2_eq_self := mul_e2_eq_self
      tower_bound_intermediate := tower_bound_intermediate
      implies_E := hnc
      gcd := hgcd
      max_distance := by linarith
      sum_derivations_apply_distributes := ⟨h_idempotent_comm, h_idempotent_prop, h_idempotent_comm_2⟩
      eval_sum_poly := ⟨uniform_quadratic_bound, h_quadratic_bound, h_quadratic_bound_3⟩
      sc := ⟨bound_integral_scaling, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩
      aux_bound_3 := ⟨na1, na2, h_property_b_result⟩
      aux_bound_height_house := ⟨h_quad_bound, h_last_component_13, h_final_bound_2⟩
      log_m0_bound := log_m0_bound
      house_bound_2 := house_bound_2 }

end bounded_height_framework.F
