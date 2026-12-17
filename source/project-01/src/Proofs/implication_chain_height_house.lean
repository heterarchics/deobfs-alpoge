import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework_2.F
open NumberField Module bounded_height_framework_2.number_field_data

theorem implication_chain_holds_algebraic_height_and_house_bound : diophantine_implication_chain_algebraic_height_and_house_bound := by
  intro h_mem_6 h_bound_69 h_intro_var_2 h_last_intro_4 h_intro_var_35 F _ _ r hr X h_log_height_nonneg_4 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, span_2, b_prime_anticommutes_with_a, local_pairing_log, hnc, hgcd⟩ := h_mem_6 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero h_log_height_nonneg_4 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have h_div : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have delta_bound_hypothesis := h_bound_69 F a c ha hc hb
  rw [h_div] at delta_bound_hypothesis
  obtain ⟨twisted_action_on_triple, nonarchimedean_valuation_sum_bound, a₂, hna, h_idempotent_comm, a_prime_decomposition, h_idempotent_prop, h_idempotent_comm_2⟩ := h_intro_var_2 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, uniform_quadratic_bound, b_prime_decomposition, h_quadratic_bound_2, h_quadratic_bound_4⟩ := h_intro_var_2 F r hr (c - a) hb
  obtain ⟨nonunit_shift_preserves_nonunit, h_nonunit_shift, c₂, nonunit_shift_result, bound_integral_scaling, aeval_tower_composition_algebra_tower_analytic_eval, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩ := h_intro_var_2 F r hr c hc
  obtain ⟨ζ, α, multi_index_sub_add_single, hsa, eα, na1, na2, h_property_b_result⟩ := h_last_intro_4 F r (by omega) a ha
  obtain ⟨ξ, β, pointwise_subset_of_family_eq, quadratic_form_bound_by_rank, eβ, h_quad_bound_2, h_last_component_17, h_final_bound_2⟩ := h_last_intro_4 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, log_m0_bound, house_bound_2⟩ := h_intro_var_35 F a c hc
  refine ⟨⟨a, c, twisted_action_on_triple, ub, nonunit_shift_preserves_nonunit, nonarchimedean_valuation_sum_bound, nb, h_nonunit_shift, a₂, b₂, c₂, ζ, α, ξ, β, multi_index_sub_add_single, pointwise_subset_of_family_eq, s₀, t₀, M₀,
    a_prime_decomposition, b_prime_decomposition, aeval_tower_composition_algebra_tower_analytic_eval, eα, eβ, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hc, ⟨hna, hnb, nonunit_shift_result, hsa, quadratic_form_bound_by_rank, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      span_2 := span_2
      b_prime_anticommutes_with_a := b_prime_anticommutes_with_a
      local_pairing_log := local_pairing_log
      primrec_composition_preserves_relation := hnc
      gcd := hgcd
      nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := by linarith
      multi_index_sub_add_single := ⟨h_idempotent_comm, h_idempotent_prop, h_idempotent_comm_2⟩
      pointwise_subset_of_family_eq := ⟨uniform_quadratic_bound, h_quadratic_bound_2, h_quadratic_bound_4⟩
      sc := ⟨bound_integral_scaling, nonvanishing_or_specialization_dichotomy_result, h_remaining_result⟩
      aux_bound_3 := ⟨na1, na2, h_property_b_result⟩
      aux_bound_height_house := ⟨h_quad_bound_2, h_last_component_17, h_final_bound_2⟩
      log_m0_bound := log_m0_bound
      house_bound_2 := house_bound_2 }

end bounded_height_framework_2.F
