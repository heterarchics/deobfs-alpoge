import Proofs.order_weight_cocycle_props

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.Order

private def complex_to_real_derivative_map (w : ℂ → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := (fderiv ℝ w t).comp (ContinuousLinearMap.mul ℝ ℂ (-I))

private theorem derivative_map_contdiff_one {U : Set ℂ} {w : ℂ → ℝ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (complex_to_real_derivative_map w) U :=
  (hw.fderiv_of_isOpen hU (by norm_num)).clm_comp contDiffOn_const

private theorem antisymmetric_derivative_equals_complex_laplacian {U : Set ℂ} {w : ℂ → ℝ} {t : ℂ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (ht : t ∈ U) : antisymmetric_derivative_pairing (complex_to_real_derivative_map w) t = complex_laplacian_of_log_norm_sq w t := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) t :=
    ((hw.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero t ht).differentiableAt
      (hU.mem_nhds ht)
  set Φ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (ContinuousLinearMap.mul ℝ ℂ (-I))
  have e : complex_to_real_derivative_map w = Φ ∘ fderiv ℝ w := rfl
  have hF : fderiv ℝ (complex_to_real_derivative_map w) t = Φ.comp (fderiv ℝ (fderiv ℝ w) t) := by
    rw [e]
    exact (Φ.hasFDerivAt.comp t hD.hasFDerivAt).fderiv
  simp [antisymmetric_derivative_pairing, complex_laplacian_of_log_norm_sq, hF, Φ]

private theorem circle_integral_derivative_map_directional (w : ℂ → ℝ) :
    circle_integral_of_form (fun t => complex_to_real_derivative_map w t) = circle_integral_of_form (fun t v => fderiv ℝ w t (-I * v)) := by
  congr 1

private theorem complement_of_balls_measurable (S : Finset ℂ) (r : Option ℂ → ℝ) :
    MeasurableSet (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
  measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)

private theorem complement_of_balls_avoids_finite_set {S : Finset ℂ} {r : Option ℂ → ℝ} (hr : ∀ β, 0 < r β) :
    ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht height_one_spectrum_of_maximal =>
  ht.2 (mem_iUnion₂.2 ⟨t, height_one_spectrum_of_maximal, mem_ball_self (hr _)⟩)

private theorem log_bound_near_pole {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C)
    {b : ℂ} (hb : b ∈ S) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, w (circle_map_with_pole (some b) r θ) ≤ 2 * a b * Real.log r + C' := by
  obtain ⟨ρ, has_retraction, hρ⟩ : ∃ ρ : ℝ, (∀ b' ∈ S.erase b, ρ < ‖b' - b‖) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b' ∈ S.erase b, ρ < ‖b' - b‖ := by
      refine (Filter.eventually_all_finset _).2 fun b' hb' => ?_
      have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb'))
      exact nhdsWithin_le_nhds (eventually_lt_nhds this)
    exact (h1.and self_mem_nhdsWithin).exists
  set g : ℂ → ℝ := fun t => ∑ b' ∈ S.erase b, a b' * Real.log (‖t - b'‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2)
  have kernel_nonzero : ∀ t ∈ closedBall b ρ, ∀ b' ∈ S.erase b, t - b' ≠ 0 := by
    intro t ht b' hb' h
    rw [sub_eq_zero] at h
    subst h
    have := has_retraction t hb'
    rw [mem_closedBall, dist_eq_norm] at ht
    linarith
  have hg : ContinuousOn g (closedBall b ρ) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun b' hb' => ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht => ?_)
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (kernel_nonzero t ht b' hb'))
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t _ => ?_)
      positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn hg
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  obtain ⟨hr0, h_exp_ineq⟩ := hr
  have h_iterate_succ : circle_map_with_pole (some b) r θ = circleMap b r θ := rfl
  rw [h_iterate_succ]
  set t := circleMap b r θ
  have product_valuation_bound_relation_valuation_construction : ‖t - b‖ = r := by
    simp [t, circleMap_sub_center, abs_of_pos hr0]
  have htS : t ∉ S := by
    intro htS
    by_cases h : t = b
    · rw [h, sub_self, norm_zero] at product_valuation_bound_relation_valuation_construction
      linarith
    · have := has_retraction t (Finset.mem_erase.2 ⟨h, htS⟩)
      linarith
  have h1 := hw t htS
  rw [← Finset.add_sum_erase S _ hb, product_valuation_bound_relation_valuation_construction, Real.log_pow] at h1
  have h2 : g t ≤ C₀ := by
    have := hC₀ t (by rw [mem_closedBall, dist_eq_norm, product_valuation_bound_relation_valuation_construction]; exact h_exp_ineq.le)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  simp only [g] at h2
  push_cast at h1
  nlinarith [h1, h2]

private theorem log_norm_inverse_shift_identity {u c : ℂ} (hu : u ≠ 0) (hc : 1 - c * u ≠ 0) :
    Real.log (‖u⁻¹ - c‖ ^ 2) = Real.log (‖1 - c * u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have e : u⁻¹ - c = (1 - c * u) * u⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [e, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
    (pow_ne_zero _ (norm_ne_zero_iff.2 (inv_ne_zero hu))), norm_inv, inv_pow, Real.log_inv]
  simp only [Real.log_pow]
  push_cast; ring

private theorem log_one_plus_inverse_norm_identity {u : ℂ} (hu : u ≠ 0) :
    Real.log (1 + ‖u⁻¹‖ ^ 2) = Real.log (1 + ‖u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have e : 1 + ‖u⁻¹‖ ^ 2 = (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2)⁻¹ := by
    rw [norm_inv]; field_simp; ring
  rw [e, Real.log_mul (by positivity) (inv_ne_zero (pow_ne_zero _ hn)), Real.log_inv, Real.log_pow]
  push_cast; ring

private theorem log_bound_at_infinity {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      w (circle_map_with_pole none r θ) ≤ 2 * -(δ + ∑ b ∈ S, a b) * Real.log r + C' := by
  set ρ : ℝ := 1 / (1 + ∑ b ∈ S, ‖b‖) with h_rho_def_3
  have hsum : 0 ≤ ∑ b ∈ S, ‖b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ : 0 < ρ := by positivity
  have h_j_bound_5 : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → ‖b * u‖ < 1 := by
    intro b hb u hu
    have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun b => ‖b‖) (fun _ _ => norm_nonneg _) hb
    rw [norm_mul]
    calc ‖b‖ * ‖u‖ ≤ ‖b‖ * ρ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ < 1 := by
        rw [h_rho_def_3, mul_one_div, div_lt_one (by positivity)]; linarith
  have kernel_nonzero : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → 1 - b * u ≠ 0 := by
    intro b hb u hu h0
    have h1 := h_j_bound_5 b hb u hu
    have h2 : b * u = 1 := by linear_combination -h0
    rw [h2] at h1
    simp at h1
  set g : ℂ → ℝ := fun u => ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) + δ * Real.log (1 + ‖u‖ ^ 2) with hg
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (closedBall 0 ρ) := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro b hb
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u hu
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (kernel_nonzero b hb u (mem_closedBall_zero_iff.1 hu)))
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u _; positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn alg_elem_in_bot_over_alg_closed
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  set u := circleMap 0 r θ with hu
  have nonvanishing_on_closed_ball : ‖u‖ = r := by simp [hu, abs_of_pos hr.1]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, nonvanishing_on_closed_ball]; exact hr.1.ne'
  have h_aeval_zero_8 : ‖u‖ ≤ ρ := nonvanishing_on_closed_ball ▸ hr.2.le
  have h_iterate_succ : circle_map_with_pole none r θ = u⁻¹ := rfl
  have htS : u⁻¹ ∉ S := by
    intro h
    apply kernel_nonzero _ h u h_aeval_zero_8
    rw [inv_mul_cancel₀ hu0, sub_self]
  have key := hw _ htS
  have h_matrix : ∑ b ∈ S, a b * Real.log (‖u⁻¹ - b‖ ^ 2) =
      ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) - (∑ b ∈ S, a b) * (2 * Real.log ‖u‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [log_norm_inverse_shift_identity hu0 (kernel_nonzero b hb u h_aeval_zero_8)]; ring
  rw [h_iterate_succ]
  rw [h_matrix, log_one_plus_inverse_norm_identity hu0, nonvanishing_on_closed_ball] at key
  have hb := hC₀ u (mem_closedBall_zero_iff.2 h_aeval_zero_8)
  rw [Real.norm_eq_abs] at hb
  have hbound : g u ≤ C₀ := (le_abs_self _).trans hb
  simp only [hg] at hbound
  rw [nonvanishing_on_closed_ball] at hbound
  linarith

private theorem exists_separated_radii_for_finset (S : Finset ℂ) : ∃ ρ > 0, ∀ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) →
    ∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ S, ‖b‖ + ρ < ρ⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → 2 * ρ < ‖b' - b‖ := by
    rw [Filter.eventually_all_finset]
    intro b _
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1)]
        with ρ hρ h_one_le_rho
      linarith [hρ.2]
    · rw [Filter.eventually_all_finset]
      intro b' _
      by_cases h_place_height_2 : b' = b
      · exact Eventually.of_forall fun _ h => absurd h_place_height_2 h
      · have hpos : 0 < ‖b' - b‖ / 2 := by
          have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 h_place_height_2)
          positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
        linarith [hρ.2]
  obtain ⟨ρ, hρ, rho_pos⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, rho_pos, fun r hr b hb => ⟨?_, fun b' hb' kernel_nonzero => ?_⟩⟩
  · have : ρ⁻¹ < (r none)⁻¹ := (inv_lt_inv₀ rho_pos (hr none).1).2 (hr none).2
    linarith [(hρ b hb).1, (hr b).2]
  · linarith [(hρ b hb).2 b' hb' kernel_nonzero, (hr b).2, (hr b').2]

private theorem integral_bound_on_punctured_ball (hG : residue_integral_formula) (hE : log_growth_lower_bound) {S : Finset ℂ} {w : ℂ → ℝ} {δ : ℝ}
    (h : subharmonic_log_bound S w δ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) ∧
      IntegrableOn (complex_laplacian_of_log_norm_sq w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complex_laplacian_of_log_norm_sq w t ≤ 4 * Real.pi * δ + ε := by
  obtain ⟨exists_lift_with_decomposition, -, a, C, hw⟩ := h
  have hS : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hw1 : ContDiffOn ℝ 1 w (↑S)ᶜ := exists_lift_with_decomposition.of_le (by norm_num)
  obtain ⟨ρ₀, h_q_pow_le_rho, hsep⟩ := exists_separated_radii_for_finset S
  set ε' := ε / (S.card + 1) with hε'
  have h_eps_pos : 0 < ε' := by positivity
  have h_psi_prop_4 : 0 < min ρ ρ₀ := lt_min hρ h_q_pow_le_rho
  set α : Option ℂ → ℝ := fun β => β.elim (-(δ + ∑ b ∈ S, a b)) a with hα
  have key : ∀ β : Option ℂ, ∃ s, 0 < s ∧ s < min ρ ρ₀ ∧
      (β ∈ S.insertNone → 4 * Real.pi * α β - ε' ≤ circle_integral_of_form (fun t => complex_to_real_derivative_map w t) β s) := by
    intro β
    by_cases hβ : β ∈ S.insertNone
    · obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          w (circle_map_with_pole β r θ) ≤ 2 * α β * Real.log r + C' := by
        cases β with
        | none => exact log_bound_at_infinity hw
        | some b => exact log_bound_near_pole hw (by simpa using hβ)
      have hf := hE S w β (α β) C' ε' hw1 h_eps_pos hC'
      obtain ⟨s, hs, h_sym_in_implies⟩ := (hf.and_eventually (Ioo_mem_nhdsGT h_psi_prop_4)).exists
      exact ⟨s, h_sym_in_implies.1, h_sym_in_implies.2, fun _ => by rw [circle_integral_derivative_map_directional]; exact hs⟩
    · exact ⟨min ρ ρ₀ / 2, by positivity, by linarith, fun h => absurd h hβ⟩
  choose r hr0 h_exp_ineq r_le_a_prime using key
  have h_separation_bound := hsep r fun β => ⟨hr0 β, (h_exp_ineq β).trans_le (min_le_right _ _)⟩
  obtain ⟨hint, heq⟩ := hG S (complex_to_real_derivative_map w) r (derivative_map_contdiff_one hS exists_lift_with_decomposition) hr0 h_separation_bound
  have jacobian_eq : EqOn (antisymmetric_derivative_pairing (complex_to_real_derivative_map w)) (complex_laplacian_of_log_norm_sq w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    fun t ht => antisymmetric_derivative_equals_complex_laplacian hS exists_lift_with_decomposition (complement_of_balls_avoids_finite_set hr0 ht)
  refine ⟨r, fun β => ⟨hr0 β, (h_exp_ineq β).trans_le (min_le_left _ _)⟩,
    hint.congr_fun jacobian_eq (complement_of_balls_measurable S r), ?_⟩
  rw [← setIntegral_congr_fun (complement_of_balls_measurable S r) jacobian_eq, heq]
  have hsum := Finset.sum_le_sum r_le_a_prime
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_insertNone, Finset.sum_insertNone] at hsum
  simp only [hα, Option.elim_none, Option.elim_some, Finset.sum_const, nsmul_eq_mul] at hsum
  have hε : (S.card : ℝ) * ε' + ε' = ε := by
    rw [hε']; field_simp
  linarith

theorem order_prop_13_main_theorem : residue_formula_and_log_growth_implies_laplacian_bound := by
  intro hG hE S w δ h
  have h_mem_filter_5 : MeasurableSet ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl.measurableSet
  have hnn : ∀ t ∈ (↑S : Set ℂ)ᶜ, 0 ≤ complex_laplacian_of_log_norm_sq w t := fun t ht => h.2.1 t ht
  have hmeas : Measurable (complex_laplacian_of_log_norm_sq w) := by
    have h1 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L 1 1 := by fun_prop
    have h2 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L I I := by fun_prop
    exact (h1.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w))).add
      (h2.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w)))
  have hδ : 0 ≤ 4 * Real.pi * δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, -, hle⟩ := integral_bound_on_punctured_ball hG hE h hε one_pos
    have : 0 ≤ ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complex_laplacian_of_log_norm_sq w t :=
      setIntegral_nonneg (complement_of_balls_measurable S r)
        fun t ht => hnn t (complement_of_balls_avoids_finite_set (fun β => (hr β).1) ht)
    linarith
  have hseq : ∀ n : ℕ, ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < 1 / ((n : ℝ) + 1)) ∧
      IntegrableOn (complex_laplacian_of_log_norm_sq w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), complex_laplacian_of_log_norm_sq w t ≤ 4 * Real.pi * δ + 1 / ((n : ℝ) + 1) :=
    fun n => integral_bound_on_punctured_ball hG hE h (by positivity) (by positivity)
  choose r hr hint hle using hseq
  set R : ℕ → Set ℂ := fun n => ball 0 (r n none)⁻¹ \ ⋃ b ∈ S, ball b (r n b) with hR
  set F : ℂ → ENNReal := fun t => ENNReal.ofReal (complex_laplacian_of_log_norm_sq w t) with hF
  have hsub : ∀ n, R n ⊆ (↑S)ᶜ := fun n => complement_of_balls_avoids_finite_set fun β => (hr n β).1
  have h_j_bound_5 : ∀ c > 0, ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := fun c hc =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)
  have aeval_height_bound_height_valuation_bounds : ∀ t ∈ (↑S : Set ℂ)ᶜ, ∀ᶠ n in atTop, t ∈ R n := by
    intro t ht
    have hb : ∀ᶠ n in atTop, ∀ b ∈ S, r n (some b) < ‖t - b‖ := by
      rw [Filter.eventually_all_finset]
      intro b hb
      have : 0 < ‖t - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hb))
      filter_upwards [h_j_bound_5 _ this] with n hn
      exact (hr n _).2.trans hn
    filter_upwards [hb, h_j_bound_5 (1 / (‖t‖ + 1)) (by positivity)] with n hn hn'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h0 := (hr n none).1
      have h1 : r n none < (‖t‖ + 1)⁻¹ := by simpa [one_div] using (hr n none).2.trans hn'
      have h2 : ‖t‖ + 1 < (r n none)⁻¹ := (lt_inv_comm₀ (by positivity) h0).2 h1
      linarith
    · simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      exact fun b hb => (hn b hb).le
  have h_l_property_2 : ∫⁻ t in (↑S)ᶜ, F t ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
    calc ∫⁻ t in (↑S)ᶜ, F t ≤ ∫⁻ t in (↑S)ᶜ, liminf (fun n => (R n).indicator F t) atTop := by
          refine setLIntegral_mono' h_mem_filter_5 fun t ht => ?_
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [aeval_height_bound_height_valuation_bounds t ht] with n hn
          rw [Set.indicator_of_mem hn]
      _ ≤ liminf (fun n => ∫⁻ t in (↑S)ᶜ, (R n).indicator F t) atTop :=
          lintegral_liminf_le fun n => (ENNReal.measurable_ofReal.comp hmeas).indicator
            (complement_of_balls_measurable S (r n))
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (4 * Real.pi * δ + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          calc ∫⁻ t in (↑S)ᶜ, (R n).indicator F t ≤ ∫⁻ t, (R n).indicator F t :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ t in R n, F t := lintegral_indicator (complement_of_balls_measurable S (r n)) _
            _ = ENNReal.ofReal (∫ t in R n, complex_laplacian_of_log_norm_sq w t) :=
                (ofReal_integral_eq_lintegral_ofReal (hint n)
                  ((ae_restrict_iff' (complement_of_balls_measurable S (r n))).2
                    (Eventually.of_forall fun t ht => hnn t (hsub n ht)))).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (4 * Real.pi * δ) := by
          refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
          simpa using (tendsto_const_nhds (x := 4 * Real.pi * δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : 0 ≤ᵐ[volume.restrict (↑S : Set ℂ)ᶜ] complex_laplacian_of_log_norm_sq w :=
    (ae_restrict_iff' h_mem_filter_5).2 (Eventually.of_forall hnn)
  have hint' : IntegrableOn (complex_laplacian_of_log_norm_sq w) (↑S)ᶜ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (h_l_property_2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hδ h_l_property_2

end bounded_height_framework.height_bound_conjectures_2.Order
