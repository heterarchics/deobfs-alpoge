module
public import Proofs.derivation_module_preserve
public import Proofs.scalar_normalization_lift
public import Proofs.cyclotomic_map_domain
public import Proofs.tangent_vector_derivations

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendence_cone_data k L] [IsAlgClosed index_degree] [transcendence_cone_data index_degree sum_type_with_bool_pair]

omit [IsAlgClosed k] [IsAlgClosed index_degree] in
private theorem transcendental_reduction_element.derivation_preserves_valuation_lt_one {t : L} (ht : R.transcendental_reduction_element t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (frame_derivative_formula : R.valuation_map_derivation_preserves_valuation_lt_one_group f < 1) : R.valuation_map_derivation_preserves_valuation_lt_one_group (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simp
  obtain ⟨c, hc⟩ := ht.scalar_normalization_existence rational_in_zmultiples_implies_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := mem_ring_iff_val_le_one.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L c⁻¹) = R.valuation_map_derivation_preserves_valuation_lt_one_group f := by
    have h := congrArg R.valuation_map_derivation_preserves_valuation_lt_one_group e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have bilinear_form_action_on_basis : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [bilinear_form_action_on_basis, Algebra.smul_def, map_mul, hvc]
  calc R.valuation_map_derivation_preserves_valuation_lt_one_group f * R.valuation_map_derivation_preserves_valuation_lt_one_group (d (c • f)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group f * 1 :=
        mul_le_mul_of_nonneg_left (mem_ring_iff_val_le_one.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed index_degree] in
private theorem transcendental_reduction_element.derivation_respects_valuation_equality {t : L} (ht : R.transcendental_reduction_element t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.reduce_element f = R.reduce_element g) :
    R.reduce_element (d f) = R.reduce_element (d g) := by
  have frame_derivative_formula : R.valuation_map_derivation_preserves_valuation_lt_one_group (f - g) < 1 :=
    (coeff_eq_zero_iff_val_lt_one (sub_mem hf hg)).1 (by rw [coeff_sub_derivation_preserves_valuation_lt_one_group hf hg, hfg, sub_self])
  have h := ht.derivation_preserves_valuation_lt_one d hd frame_derivative_formula
  rw [map_sub] at h
  have h0 := (coeff_eq_zero_iff_val_lt_one (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [coeff_sub_derivation_preserves_valuation_lt_one_group (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed index_degree] in
theorem transcendental_reduction_element.derivation_induces_on_quotient {t : L} (ht : R.transcendental_reduction_element t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ fourier_transform_sum_b_identity : Derivation index_degree sum_type_with_bool_pair sum_type_with_bool_pair, ∀ f ∈ R.W, R.reduce_element (d f) = fourier_transform_sum_b_identity (R.reduce_element f) := by
  choose lift h_lift_7 hlift using R.valuation_surjective_derivation_preserves_valuation_lt_one_group
  have hφ : ∀ f ∈ R.W, R.reduce_element (d (lift (R.reduce_element f))) = R.reduce_element (d f) :=
    fun f hf => ht.derivation_respects_valuation_equality d hd (h_lift_7 _) hf (hlift _)
  let φ : sum_type_with_bool_pair →ₗ[index_degree] sum_type_with_bool_pair :=
    { toFun := fun b => R.reduce_element (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.reduce_element (lift b + lift c) := by
          rw [additive_char_p_frobenius_coefficients_3 (h_lift_7 b) (h_lift_7 c), hlift, hlift]
        rw [e, hφ _ (add_mem (h_lift_7 b) (h_lift_7 c)), map_add,
          additive_char_p_frobenius_coefficients_3 (hd _ (h_lift_7 b)) (hd _ (h_lift_7 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.reduction_surjective a
        have hs := smul_linear_char_p_frobenius_coefficients hα (h_lift_7 b)
        have e : R.reduce_base_element α • b = R.reduce_element (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (smul_linear_char_p_frobenius_coefficients hα (hd _ (h_lift_7 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.reduce_element (lift b * lift c) := by
      rw [coeff_mul_2 (h_lift_7 b) (h_lift_7 c), hlift, hlift]
    have hb := hd _ (h_lift_7 b)
    have hc := hd _ (h_lift_7 c)
    show R.reduce_element (d (lift (b * c))) = b • R.reduce_element (d (lift c)) + c • R.reduce_element (d (lift b))
    rw [e, hφ _ (mul_mem (h_lift_7 b) (h_lift_7 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      additive_char_p_frobenius_coefficients_3 (mul_mem (h_lift_7 b) hc) (mul_mem (h_lift_7 c) hb), coeff_mul_2 (h_lift_7 b) hc,
      coeff_mul_2 (h_lift_7 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem transcendental_reduction_element.seminorm_transfer {x : L} (hx : R.transcendental_reduction_element x) (hs : transcendental_separable_field_extension_valuation k x)
    (hs' : transcendental_separable_field_extension_valuation index_degree (R.reduce_element x)) : R.separating_element_data x := by
  obtain ⟨y, hy, hfr⟩ := hx.algebraic_power_basis_from_separating hs'
  have hmem : ∀ f ∈ R.W, dual_derivation k x f ∈ R.W := fun f hf =>
    hfr.derivation_preserves_module_polynomial hy hs' (dual_derivation k x) (by rw [differential_at_tangent_vector_of_unit hs]; exact one_mem _) hf
  obtain ⟨fourier_transform_sum_b_identity, hdb⟩ := hx.derivation_induces_on_quotient (dual_derivation k x) hmem
  have h1 : fourier_transform_sum_b_identity (R.reduce_element x) = 1 := by rw [← hdb x hx.mem, differential_at_tangent_vector_of_unit hs, coeff_one_2]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, derivation_is_scalar_multiple_of_tangent hs' fourier_transform_sum_b_identity, Derivation.smul_apply, h1, one_smul]

private theorem finmap_degree_monotone {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem degree_preservation_with_transcendental.existence_of_special_element_derivation_preserves_valuation_lt_one_group (h : R.degree_preservation_with_transcendental) :
    ∃ x, R.transcendental_reduction_element x ∧ transcendental_separable_field_extension_valuation index_degree (R.reduce_element x) := by
  classical
  obtain ⟨t, ht⟩ := h.h_trans_reduction
  obtain ⟨Q, hQ⟩ := exists_place_over_prime ht.transcendental (0 : index_degree)
  have h_matrix_eq_3 : Q.1 (R.reduce_element t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := approximation_with_prescribed_valuation ht.transcendental h_matrix_eq_3
  obtain ⟨m₁, hm₁⟩ := ht.eventual_module_surjectivity h.v_rank_eq_g
  set m := max m₀ m₁
  obtain ⟨b, hbL, corollary_Q, h_b_ne_zero_2, h_lin_indep_9⟩ := hm₀ m (le_max_left _ _) (monomial_weight index_degree (R.reduce_element t))⁻.support
  obtain ⟨a, h_a_le_l, a_not_mem_w, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have h_transcendental_4 : Transcendental index_degree b := by
    rw [transcendental_iff_not_in_range]
    rintro ⟨c, rfl⟩
    rw [place_type_measure_minkowski_constructions.valuation_complex_scalar_zero] at h_b_ne_zero_2
    exact zero_ne_one h_b_ne_zero_2
  have hle : m • (monomial_weight index_degree (R.reduce_element t))⁻ ≤ (monomial_weight index_degree b)⁻ := by
    intro P
    by_cases hP : P ∈ (monomial_weight index_degree (R.reduce_element t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((inverse_valuation_zero_iff).2 h_matrix_eq_3)
      have add_order_eq_n := h_lin_indep_9 P hP hPQ
      rw [← valuation_of_element] at add_order_eq_n
      rw [negPart_def (monomial_weight index_degree b), Finsupp.sup_apply, Finsupp.neg_apply, add_order_eq_n, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (monomial_weight index_degree b)) P
  refine ⟨a, transcendental_element_degree_bound_derivation_preserves_valuation_lt_one_group (hab ▸ h_transcendental_4) (nsmul_nonneg (negPart_nonneg _) m) h_a_le_l ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.inverse_degree_preserved, ← map_nsmul]
    exact finmap_degree_monotone hle
  · rw [hab]
    exact ⟨h_transcendental_4, valuation_one_implies_separable Q h_b_ne_zero_2⟩

theorem degree_preservation_with_transcendental.existence_of_element_char_zero [CharZero k] (h : R.degree_preservation_with_transcendental) : ∃ x, R.separating_element_data x := by
  obtain ⟨x, hx, hs'⟩ := h.existence_of_special_element_derivation_preserves_valuation_lt_one_group
  have pred_trace := transcendental_over_base_field hx.transcendental
  have := transcendental_finite_dimensional_valuation_derivation_degree pred_trace
  exact ⟨x, hx.seminorm_transfer ⟨pred_trace, inferInstance⟩ hs'⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
