import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace opaque_prop_chain_step

open scoped LaurentSeries

theorem laurent_series_nonneg_order_iff_no_neg_coeffs {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem laurent_derivative_coeff_laurent_series_map_coefficients {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem laurent_series_derivative_preserves_nonneg_order {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← laurent_series_nonneg_order_iff_no_neg_coeffs] at hf ⊢
  intro n hn
  rw [laurent_derivative_coeff_laurent_series_map_coefficients]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem laurent_series_order_one_derivative_order_zero {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp rational_in_zmultiples_implies_zero
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (laurent_series_derivative_preserves_nonneg_order f (by rw [hf]; norm_num))⟩

theorem laurent_series_mul_order_nonneg_iff {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (corollary_Q : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, corollary_Q, add_zero]

end opaque_prop_chain_step

theorem opaque_prop_chain_step : prop_a_f_g_j_k := by
  intro G divisibility_constraints_full cover_data_lift_frame_transfer direct_sum_preserves_structure F K _ _ _ _ h_le_hi j t m hz ht hm s
  have h_prob : transcendental_extension_field_extension_valuation F K := h_le_hi.1
  obtain ⟨P, h_p_exists, hP⟩ := (G.valuation_embeddings F K).2 j
  have h_second_intro : Over F P := h_p_exists.1
  obtain ⟨A, hA, h_sigma_3⟩ : ∃ A : Subalgebra F K, dedekind_fraction_ring_structure A ∧ (A : Set K) ⊆ P := by
    have block_to_move_alt := (G.transcendental_valuation F K h_prob t ht).1
    rcases block_to_move_alt.2.2 P h_second_intro with h | h
    · exact ⟨_, block_to_move_alt.1, h⟩
    · exact ⟨_, block_to_move_alt.2.1, h⟩
  obtain ⟨z, h_z_in_analytic, h_closure_prop_2, h_witness_141⟩ := direct_sum_preserves_structure F K h_prob A P hA h_sigma_3
  have hbij := (G.conjecture_main_props F K h_prob).2.2 z h_closure_prop_2
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have house_pow_le_pow_house : ∀ c : K, omega_tprod F m (c • KaehlerDifferential.D F K z) =
      c ^ m • omega_tprod F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (divisibility_constraints_full F K h_prob z m h_closure_prop_2).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := cover_data_lift_frame_transfer F K h_le_hi j z m ⟨π, hπ⟩ h_closure_prop_2.1 hm
  have pi_eq_aeval : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have euler_eval_in_span : e ∈ P := by
    have hmem : omega_tprod F m (KaehlerDifferential.D F K π) ∈ submodule_span_differential F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => pi_eq_aeval, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, house_pow_le_pow_house, h_witness_141] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨pi_ne_zero_2, h_card_option_le⟩ := opaque_prop_chain_step.laurent_series_order_one_derivative_order_zero (j π) hπ
  have h_trace_comp := (hch.2 π e).1 he.symm
  have norm_nonneg_z : (LaurentSeries.derivative F (j z)).order = 0 := by
    have h_z_eq_neg_sum : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      opaque_prop_chain_step.laurent_series_derivative_preserves_nonneg_order _ ((hP z).2 (h_sigma_3 h_z_in_analytic))
    have lift_zeros_mod_nilpotent : 0 ≤ (j e).order := (hP e).2 euler_eval_in_span
    have poly_subst_rename : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_trace_comp
      exact pi_ne_zero_2 h_trace_comp
    rw [h_trace_comp, HahnSeries.order_mul poly_subst_rename hch.1] at h_card_option_le
    omega
  have h_height_pair_u_one := (hch.2 t d).1 hd.symm
  have h_set_eq_singleton : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have group_convolution_form : s • omega_tprod F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • omega_tprod F m (KaehlerDifferential.D F K z) := by
    rw [← hd, house_pow_le_pow_house, smul_smul]
  have h_admissible_representability : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [h_height_pair_u_one, map_mul, map_pow, mul_pow]
    ring
  rw [h_set_eq_singleton, group_convolution_form, h_witness_141, opaque_prop_chain_step.laurent_series_nonneg_order_iff_no_neg_coeffs, h_admissible_representability,
    opaque_prop_chain_step.laurent_series_mul_order_nonneg_iff _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, norm_nonneg_z, smul_zero]), hP]

end bounded_height_framework.smooth_proper_integral_curve
