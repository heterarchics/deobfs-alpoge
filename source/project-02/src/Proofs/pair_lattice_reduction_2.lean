import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3
import Proofs.divisor_rank_bound

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField

theorem pair_main_theorem_pair_lattice_reduction_properties_3 : derivation_control_implies_transition_matrix := by
  intro hL k F _ _ _ _ E U hU total_coeff_degree h2
  by_contra kernel_nonzero
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, h_u_nonzero, h_u0_le_u⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, h_u1_not_span, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton h_u0_le_u] at hle
    omega
  have h_phi_in_intermediate_field : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, h_u_nonzero, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := h_phi_in_intermediate_field u₁ h_u1_not_span
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ h_u0_le_u]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨h_hom_bound, hfin⟩ := hL.intermediate_field k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have h_coeff_eq_15 : finrank F₀ F ≠ 1 := fun h => kernel_nonzero (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : divisor_data k F := E + property_closed_under_division k u₀ with hD
  have h_diff_on_aeval : ∀ Q, D Q = E Q + Q.to_fin_conversion u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, valuation_agrees_with hL.valuation_finite_support_3 h_u0_le_u]
  have h_e_bounded : ∀ u ∈ U, u ≠ 0 → ∀ Q : valuation_subring_data_reduced_basis_valuation k F, -E Q ≤ Q.to_fin_conversion u := fun u hu hu0 Q =>
    (Q.iff_le_valuation hu0).mp ((hL.valuation_ring_membership k F E u).mp (hU hu) Q)
  have h_log_disc_nonneg_2 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [h_diff_on_aeval]
    have := h_e_bounded u₀ h_u_nonzero h_u0_le_u Q
    omega
  have total_deg_le_d : D.degree_2 = E.degree_2 := by rw [hD, divisor_data.add_is_additive, hL.valuation_sep k F u₀ h_u0_le_u, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero h_u0_le_u)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have finrank_eq_4 : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have h_approximation_3 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using h_phi_in_intermediate_field u hu
  have h_third_2 : V ≤ bounded_element_submodule k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.valuation_ring_membership k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.to_fin_conversion (u * u₀⁻¹)
    rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k F Q _ _ hu0 (inv_ne_zero h_u0_le_u), Q.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio h_u0_le_u, h_diff_on_aeval]
    have := h_e_bounded u hu hu0 Q
    omega
  obtain ⟨E₀, h_chart_exists, h_chart_structure_2, h_chart_structure⟩ := divisor_rank_bound.exists_chart_structure F₀ hL D h_log_disc_nonneg_2
  have h_norm_bound_13 := divisor_rank_bound.rank_bound_via_divisor_comparison F₀ hL D E₀ h_chart_structure_2 V h_approximation_3 h_third_2
  have hdim := hL.rank_upper_bound_2 k F₀ E₀ h_chart_exists
  have h_one_le_pow_7 : (2 : ℤ) * E₀.degree_2 ≤ finrank F₀ F * E₀.degree_2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) h_chart_exists
  rw [finrank_eq_4] at h_norm_bound_13
  have h_main_result_4 : (finrank k U : ℤ) ≤ finrank k (bounded_element_submodule k E₀) := by exact_mod_cast h_norm_bound_13
  omega

end bounded_height_framework.reduced_basis_valuation.Pair
