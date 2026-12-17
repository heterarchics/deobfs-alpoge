import Proofs.order_weight_cocycle_props

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.Order

private lemma continuous_on_laplacian {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (complex_laplacian_of_log_norm_sq w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma nonneg_sqrt_norm_bound (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ circle_integral_of_form (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma finite_set_min_separation_order_weight_and_properties (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem main_order_theorem_order_weight_and_properties_4 : residue_laplacian_vanishing_implies_sum_of_masses := by
  intro h_intro_var_37 h_remaining_21 h_transfer_property S w a m δ K hw ha h_extra_46 hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, top_val_eq⟩ := h_remaining_21 S w δ hw
  have hessian_zero : ∀ t ∉ S, 0 ≤ complex_laplacian_of_log_norm_sq w t := hw.2.1
  have hcont : ContinuousOn (complex_laplacian_of_log_norm_sq w) (↑S)ᶜ := continuous_on_laplacian hw.1 hSo
  obtain ⟨η, hη, eta_le_one_2, hsep⟩ := finite_set_min_separation_order_weight_and_properties S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', epsilon_positive⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have h_forall_j_2 : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |circle_integral_of_form (fun t => a t) β r - m β| ≤ K * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β r) := by
    intro β
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |circle_integral_of_form (fun t => a t) β r - m β| ≤ K * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (aeval_height_bound_height_valuation_bounds.and_frequently (h_transfer_property S (complex_laplacian_of_log_norm_sq w) β ε' hcont hessian_zero hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 h_exp_ineq h_r_cond hrm using h_forall_j_2
  have h_geom_sum : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have computable_bound_existence_established : r (some b) < η := h_exp_ineq (some b)
    refine ⟨?_, fun b' hb' kernel_nonzero => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := h_exp_ineq none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have r_ne_zero : r (some b') < η := h_exp_ineq (some b')
      have := hsep b hb b' hb' kernel_nonzero
      linarith
  obtain ⟨h_nonunit_lt_one, h_cont_diff_7⟩ := h_intro_var_37 S a r ha hr0 h_geom_sum
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht height_one_spectrum_of_maximal =>
    ht.2 (mem_iUnion₂.2 ⟨t, height_one_spectrum_of_maximal, mem_ball_self (hr0 _)⟩)
  have h_chi_mul : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, circle_integral_of_form (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), antisymmetric_derivative_pairing a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |antisymmetric_derivative_pairing a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (antisymmetric_derivative_pairing a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |antisymmetric_derivative_pairing a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complex_laplacian_of_log_norm_sq w t :=
      setIntegral_mono_on (h_nonunit_lt_one.abs.const_mul _) (hint.mono_set hUS) h_chi_mul
        fun t ht => h_extra_46 t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complex_laplacian_of_log_norm_sq w t ≤
        ∫ t in (↑S)ᶜ, complex_laplacian_of_log_norm_sq w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall hessian_zero)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [h_cont_diff_7, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have log_height_bound : ∀ β ∈ S.insertNone, |m β - circle_integral_of_form (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := nonneg_sqrt_norm_bound (complex_laplacian_of_log_norm_sq w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (h_r_cond β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, circle_integral_of_form (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - circle_integral_of_form (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum log_height_bound
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, circle_integral_of_form (fun t => a t) β (r β))
  have h_algebra_map : 0 ≤ |K| * ε' := by positivity
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.Order
