module
public import Proofs.derivation_valuation_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem separating_element_data.norm_eq_one_under_specialization {x z : L} (hx : R.separating_element_data x) (hz : z ∈ R.W)
    (hs : dual_separation_condition index_degree (R.reduce_element z)) : R.valuation_map_derivation_preserves_valuation_lt_one_group (dual_derivation k x z) = 1 := by
  refine residue_nonzero_iff_val_eq_one.1 ?_
  rw [hx.witte_deriv_comm z hz]
  exact (tangent_vector_iff_differential_nonzero hx.frobenius_coeffs).1 hs

theorem separating_element_data.z_inherits_property {x z : L} (hx : R.separating_element_data x) (hz : z ∈ R.W)
    (hs : dual_separation_condition index_degree (R.reduce_element z)) : R.separating_element_data z := by
  have hw := hx.norm_eq_one_under_specialization hz hs
  have hw0 : dual_derivation k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : dual_separation_condition k z := (tangent_vector_iff_differential_nonzero hx.isSeparating).2 hw0
  have hquot : ∀ f, dual_derivation k z f = dual_derivation k x f / dual_derivation k x z := fun f => by
    rw [tangent_vector_chain_rule hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hx.h_derivative_in_w f hf) hw).1
  · rw [hquot, (valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hx.h_derivative_in_w f hf) hw).2, hx.witte_deriv_comm f hf, hx.witte_deriv_comm z hz,
      tangent_vector_chain_rule hx.frobenius_coeffs hs (R.reduce_element f),
      mul_div_cancel_left₀ _ ((tangent_vector_iff_differential_nonzero hx.frobenius_coeffs).1 hs)]

theorem degree_preservation_with_transcendental.property_from_char_zero [CharZero k] (h : R.degree_preservation_with_transcendental) {z : L}
    (hs : dual_separation_condition index_degree (R.reduce_element z)) : R.separating_element_data z := by
  obtain ⟨x, hx⟩ := h.existence_of_element_char_zero
  have hz : z ∈ R.W := by
    by_contra hz
    rw [coeff_of_not_mem_support hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.z_inherits_property hz hs

theorem full_degree_preservation_over_subfield.existence_of_element_char_zero [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.full_degree_preservation_over_subfield K) :
    ∃ z : K, R.separating_element_data (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.h_trans_reduction
  have hg : R.degree_preservation_with_transcendental := ⟨⟨_, hx0⟩, h.different_exponent_formula⟩
  obtain ⟨x, hx⟩ := hg.existence_of_element_char_zero
  obtain ⟨f, hf⟩ : ∃ f : K, dual_derivation index_degree (R.reduce_element x) (R.reduce_element (algebraMap K L f)) ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have existence_of_differentiable_determinant_function : ∀ b ∈ adjoin index_degree (Set.range fun f : K => R.reduce_element (algebraMap K L f)),
        dual_derivation index_degree (R.reduce_element x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact cubic_diophantine_bound_for_helper_fn f
      | algebraMap a => exact (dual_derivation index_degree (R.reduce_element x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := existence_of_differentiable_determinant_function (R.reduce_element x) (by rw [h.adjoin_conjugate_ranges_is_top]; exact IntermediateField.mem_top)
    rw [differential_at_tangent_vector_of_unit hx.frobenius_coeffs] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.property_from_char_zero ((tangent_vector_iff_differential_nonzero hx.frobenius_coeffs).2 hf)⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
