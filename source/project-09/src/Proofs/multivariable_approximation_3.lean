import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace bounded_height_framework.main_multivariable_approximation

private lemma hessian_additive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f + g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have h1 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_cond
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_cond.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h1.fderiv_eq, fderiv_add hf1 hg1]
  simp only [add_apply]
  ring

private lemma sublevel_set_open (hL : second_derivative_axioms) {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} {ρ : complex_vector_main_multivariable_approximation n → ℝ}
    (sym_implies : IsOpen Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω) (h_main_hypothesis : ∀ y ∈ Ω, ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation ρ y v)
    (h_compact : ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}) (c : ℝ) : admissible_exhaustion {y ∈ Ω | ρ y < c} := by
  set χ : ℝ → ℝ := fun t => (c - t)⁻¹
  have hderiv : ∀ t, t ≠ c → HasDerivAt χ (-(-1) / (c - t) ^ 2) t := fun t ht =>
    ((hasDerivAt_id t).const_sub c).inv (sub_ne_zero.2 (Ne.symm ht))
  have h_second_in_k0 : ∀ t, t < c → 0 ≤ deriv χ t ∧ 0 ≤ deriv (deriv χ) t := by
    intro t ht
    have hct : 0 < c - t := sub_pos.2 ht
    refine ⟨?_, ?_⟩
    · rw [(hderiv t ht.ne).deriv]
      positivity
    · have heq : deriv χ =ᶠ[𝓝 t] fun s => ((c - s) ^ 2)⁻¹ := by
        filter_upwards [eventually_ne_nhds ht.ne] with s hs
        rw [(hderiv s hs).deriv]
        ring
      have hd : HasDerivAt (fun s => ((c - s) ^ 2)⁻¹)
          (-(2 * (c - t) ^ (2 - 1) * (-1)) / ((c - t) ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_sub c).pow 2).inv (pow_ne_zero 2 hct.ne')
      rw [heq.deriv_eq, hd.deriv]
      have : 0 ≤ 2 * (c - t) ^ (2 - 1) := by positivity
      have : 0 ≤ ((c - t) ^ 2) ^ 2 := by positivity
      apply div_nonneg _ this
      linarith
  refine ⟨hρ.continuousOn.isOpen_inter_preimage sym_implies isOpen_Iio, fun y => χ (ρ y), ?_, ?_, ?_⟩
  · refine ((contDiffOn_const.sub (hρ.mono (sep_subset _ _))).inv ?_)
    intro y hy
    exact sub_ne_zero.2 (Ne.symm hy.2.ne)
  · intro y hy v
    have h_cont_diff : ContDiffAt ℝ 2 ρ y :=
      (hρ.contDiffAt (sym_implies.mem_nhds hy.1)).of_le (by simp)
    have h_chi_zero : ContDiffAt ℝ 2 χ (ρ y) :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (Ne.symm hy.2.ne))
    have key := hL.2.2.1 (complex_vector_main_multivariable_approximation n) χ ρ y v h_cont_diff h_chi_zero
    change 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (χ ∘ ρ) y v
    rw [key]
    obtain ⟨h1, h2⟩ := h_second_in_k0 (ρ y) hy.2
    have := h_main_hypothesis y hy.1 v
    positivity
  · intro a
    rcases le_or_gt a 0 with ha | ha
    · convert isCompact_empty
      ext y
      exact ⟨fun hy => absurd hy.2 (not_le.2 (lt_of_le_of_lt ha (inv_pos.2 (sub_pos.2 hy.1.2)))),
        fun hy => hy.elim⟩
    · convert h_compact (c - a⁻¹) using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hyc⟩, hya⟩
        refine ⟨hy, ?_⟩
        have := (inv_le_comm₀ (sub_pos.2 hyc) ha).1 hya
        linarith
      · rintro ⟨hy, hya⟩
        have hia : 0 < a⁻¹ := inv_pos.2 ha
        have hyc : ρ y < c := by linarith
        refine ⟨⟨hy, hyc⟩, ?_⟩
        exact (inv_le_comm₀ (sub_pos.2 hyc) ha).2 (by linarith)

private lemma weighted_avg_bound {n : ℕ} {ρ w : complex_vector_main_multivariable_approximation n → ℝ} {s B : ℝ} {y : complex_vector_main_multivariable_approximation n} (hρ : radial_mollifier ρ)
    (hs : 0 < s) (hB : 0 ≤ B) (hw : ∀ z ∈ closedBall y s, w z ≤ B) : mollified_function_value ρ s w y ≤ B := by
  unfold mollified_function_value
  by_cases hint : Integrable (fun ζ => ρ ζ * w (y + s • ζ))
  · have h_roots_3 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; norm_num)
    calc ∫ ζ, ρ ζ * w (y + s • ζ) ≤ ∫ ζ, ρ ζ * B := by
          refine integral_mono hint (h_roots_3.mul_const B) (fun ζ => ?_)
          by_cases hζ : ρ ζ = 0
          · simp [hζ]
          · have hmem : ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
            rw [mem_ball_zero_iff] at hmem
            have hz : y + s • ζ ∈ closedBall y s := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_of_le_one_right hs.le hmem.le
            exact mul_le_mul_of_nonneg_left (hw _ hz) (hρ.2.1 ζ)
      _ = B := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
  · rw [integral_undef hint]
    exact hB

private lemma local_uniform_bound_main_multivariable_approximation (hH : cauchy_integral_torus) {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)}
    {g : complex_vector_main_multivariable_approximation n → ℂ} {φ : complex_vector_main_multivariable_approximation n → ℝ} {W : ℕ → complex_vector_main_multivariable_approximation n → ℝ} {U : ℕ → Set (complex_vector_main_multivariable_approximation n)} {h : ℕ → complex_vector_main_multivariable_approximation n → ℂ}
    {M : ENNReal} (hM : M ≠ ⊤) (hg : ContinuousOn g Ω) (hφ : ContinuousOn φ Ω) (hU : ∀ k, IsOpen (U k))
    (hh : ∀ k, DifferentiableOn ℂ (h k) (U k))
    (hest : ∀ k, top_val (U k) (fun y => ‖g y - h k y‖ ^ 2) (φ + W k) ≤ M)
    (hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k in atTop, ball y r ⊆ U k ∧ ∀ z ∈ ball y r, W k z ≤ B) :
    ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧ ∀ z ∈ ball y s, ‖h k z‖ ≤ b := by
  intro y hy
  obtain ⟨r, hr, hsub, B, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hloc y hy
  obtain ⟨analytic_group_data, strong_kernel_prop⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hg.mono hsub)
  obtain ⟨bound_from_continuous, h_continuous_bound_3⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hφ.mono hsub)
  set V : ENNReal := volume (ball (0 : complex_vector_main_multivariable_approximation n) (r / 2)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (by linarith)).ne'
  have h_good_limit_2 : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₁ : ENNReal := ENNReal.ofReal (2 * analytic_group_data ^ 2)
  set c₂ : ENNReal := ENNReal.ofReal (2 * Real.exp (bound_from_continuous + B))
  set A : ENNReal := c₁ * volume (ball y r) + c₂ * M with hA
  have h_extra_22 : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩
  refine ⟨r / 2, by linarith, Real.sqrt (A.toReal / V.toReal), ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with k ⟨hball, coeff_sum_bounded⟩
  have half_r_s_eq : ball y (r / 2) ⊆ U k := (ball_subset_ball (by linarith)).trans hball
  refine ⟨(hh k).mono half_r_s_eq, fun z hz => ?_⟩
  have h_ball_subset_2 : ball z (r / 2) ⊆ ball y r := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hz
    linarith
  have h_sieve_weight := ((hH n (U k) (hU k)).1 (h k) (hh k)).2 z (r / 2) (by linarith) (h_ball_subset_2.trans hball)
  rw [Measure.addHaar_ball_center] at h_sieve_weight
  have existence_special_eigenvector : ∀ x ∈ ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) ≤
      c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
    intro x hx
    have hxc : x ∈ closedBall y r := ball_subset_closedBall hx
    have hgx : ‖g x‖ ≤ analytic_group_data := strong_kernel_prop x hxc
    have h_phi_eval_eq : φ x ≤ bound_from_continuous := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h_continuous_bound_3 x hxc)
    have hWx : W k x ≤ B := coeff_sum_bounded x hx
    set d := ‖g x - h k x‖ ^ 2 with hd
    have moller_character_formula : 0 ≤ d := by positivity
    have hsq : ‖h k x‖ ^ 2 ≤ 2 * analytic_group_data ^ 2 + 2 * d := by
      have h1 : ‖h k x‖ ≤ ‖g x‖ + ‖g x - h k x‖ := by
        have := norm_sub_le (g x) (g x - h k x)
        simpa using this
      have h2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have e1 : ‖h k x‖ ^ 2 ≤ (‖g x‖ + ‖g x - h k x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖g x‖ ^ 2 ≤ analytic_group_data ^ 2 := pow_le_pow_left₀ h2 hgx 2
      have eval_rename_sum_inr_eq_aeval_map : (‖g x‖ + ‖g x - h k x‖) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖g x - h k x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g x‖ - ‖g x - h k x‖)]
      rw [hd]
      linarith
    have exp_nilpotent_intertiner : d ≤ Real.exp (bound_from_continuous + B) * (d * Real.exp (-(φ + W k) x)) := by
      have he : 1 ≤ Real.exp (bound_from_continuous + B) * Real.exp (-(φ + W k) x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        simp only [Pi.add_apply]
        linarith
      nlinarith
    calc ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ENNReal.ofReal (2 * analytic_group_data ^ 2 + 2 * Real.exp (bound_from_continuous + B) * (d * Real.exp (-(φ + W k) x))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = c₁ + c₂ * ENNReal.ofReal (d * Real.exp (-(φ + W k) x)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * Real.exp (bound_from_continuous + B)) (by positivity)]
  have hint : ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2) ≤ A := by
    calc ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ∫⁻ x in ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) := lintegral_mono_set h_ball_subset_2
      _ ≤ ∫⁻ x in ball y r, (c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x))) :=
          setLIntegral_mono' measurableSet_ball existence_special_eigenvector
      _ = c₁ * volume (ball y r) +
            c₂ * ∫⁻ x in ball y r, ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A := by
          rw [hA]
          gcongr
          exact (lintegral_mono_set hball).trans (hest k)
  have hle : ENNReal.ofReal (‖h k z‖ ^ 2) ≤ A / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl h_good_limit_2)).2 (h_sieve_weight.trans hint)
  have finrank_eq_2 : ‖h k z‖ ^ 2 ≤ A.toReal / V.toReal := by
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top h_extra_22 hV0)).1 hle
  calc ‖h k z‖ = Real.sqrt (‖h k z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A.toReal / V.toReal) := Real.sqrt_le_sqrt finrank_eq_2

theorem main_result_42 : prop_implication_chain_d_main_multivariable_approximation := by
  intro hL hH hS hW n Ω g F φ w sym_implies hw hD
  obtain ⟨h_is_open_2, ρ, hρ, rho_witness, h_teichmuller_mem⟩ := sym_implies
  obtain ⟨⟨b, hb⟩, local_smoothness⟩ := hS n
  have w_omega_bound := local_smoothness Ω w b h_is_open_2 hw hb
  by_cases hM : top_val Ω F (w + φ) = ⊤
  · exact ⟨0, differentiableOn_const 0, by rw [hM, ENNReal.mul_top two_ne_zero]; exact le_top⟩
  obtain ⟨hgs, phi_comp_i_eq_s, hFc, gaussian_summability_bound⟩ := hD
  have rho_continuous_on : ContinuousOn ρ Ω := hρ.continuousOn
  have hopen : ∀ c : ℝ, IsOpen {y ∈ Ω | ρ y < c} := fun c => rho_continuous_on.isOpen_inter_preimage h_is_open_2 isOpen_Iio
  have hδ : ∀ k : ℕ, ∃ δ > 0, cthickening δ {y ∈ Ω | ρ y ≤ k + 1} ⊆ Ω := fun k =>
    (h_teichmuller_mem _).exists_cthickening_subset_open h_is_open_2 (sep_subset _ _)
  choose δ h_delta_2 h_delta_3 using hδ
  set s : ℕ → ℝ := fun k => min (δ k) (1 / ((k : ℝ) + 1)) with h_s_def
  have h_sqrt_pos_2 : ∀ k, 0 < s k := fun k => lt_min (h_delta_2 k) (by positivity)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (h_sqrt_pos_2 k).le) (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have h_closed_ball_subset : ∀ k : ℕ, ∀ y ∈ Ω, ρ y < k + 1 → closedBall y (s k) ⊆ Ω := fun k y hy h_cont_diff =>
    ((closedBall_subset_cthickening (show y ∈ {y ∈ Ω | ρ y ≤ (k : ℝ) + 1} from ⟨hy, h_cont_diff.le⟩) _).trans (cthickening_mono (min_le_left _ _) _)).trans (h_delta_3 k)
  set W : ℕ → complex_vector_main_multivariable_approximation n → ℝ := fun k => mollified_function_value b (s k) w with h_weight_def
  have rho_lt_bound : ∀ (k : ℕ) (y : complex_vector_main_multivariable_approximation n), y ∈ Ω → ρ y < k + 1 →
      ContDiffAt ℝ ∞ (W k) y ∧ w y ≤ W k y ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (W k) y v := fun k y hy h_cont_diff =>
    w_omega_bound.2 (s k) (h_sqrt_pos_2 k) y (h_closed_ball_subset k y hy h_cont_diff)
  have step : ∀ k : ℕ, ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (interior {y ∈ Ω | ρ y ≤ k}) ∧
      top_val (interior {y ∈ Ω | ρ y ≤ k}) (fun y => ‖g y - h y‖ ^ 2) (φ + W k) ≤ 2 * top_val Ω F (w + φ) := by
    intro k
    have hsub : {y ∈ Ω | ρ y < k + 1} ⊆ Ω := sep_subset _ _
    have hdom : valuation_bound_def {y ∈ Ω | ρ y < k + 1} g F (φ + W k) := by
      refine ⟨hgs.mono hsub, (phi_comp_i_eq_s.mono hsub).add fun y hy => (rho_lt_bound k y hy.1 hy.2).1.contDiffWithinAt,
        hFc.mono hsub, fun y hy => ⟨(gaussian_summability_bound y hy.1).1, fun v => ?_⟩⟩
      have cont_diff_at_two : ContDiffAt ℝ 2 φ y := (phi_comp_i_eq_s.contDiffAt (h_is_open_2.mem_nhds hy.1)).of_le (by simp)
      have cont_diff_at : ContDiffAt ℝ 2 (W k) y := (rho_lt_bound k y hy.1 hy.2).1.of_le (by simp)
      rw [hessian_additive cont_diff_at_two cont_diff_at]
      have h1 := (gaussian_summability_bound y hy.1).2 v
      have h2 := (rho_lt_bound k y hy.1 hy.2).2.2 v
      exact ⟨by linarith [h1.1], h1.2.trans (mul_le_mul_of_nonneg_left (by linarith) (gaussian_summability_bound y hy.1).1)⟩
    obtain ⟨h, hd, he⟩ := hW n {y ∈ Ω | ρ y < k + 1} {y ∈ Ω | ρ y ≤ k} g F (φ + W k)
      (sublevel_set_open hL h_is_open_2 hρ rho_witness h_teichmuller_mem _) (h_teichmuller_mem _) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hdom
    refine ⟨h, hd, he.trans ?_⟩
    gcongr
    calc top_val {y ∈ Ω | ρ y < k + 1} F (φ + W k) ≤ top_val {y ∈ Ω | ρ y < k + 1} F (w + φ) := by
          refine setLIntegral_mono' (hopen _).measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          have := (rho_lt_bound k y hy.1 hy.2).2.1
          simp only [Pi.add_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (gaussian_summability_bound y hy.1).1
      _ ≤ top_val Ω F (w + φ) := lintegral_mono_set hsub
  choose h non_splitting_chain hest using step
  have h_mem_set_3 : ∀ k : ℕ, {y ∈ Ω | ρ y < k} ⊆ interior {y ∈ Ω | ρ y ≤ k} := fun k =>
    interior_maximal (fun y hy => ⟨hy.1, hy.2.le⟩) (hopen _)
  have hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k : ℕ in atTop,
      ball y r ⊆ interior {y ∈ Ω | ρ y ≤ k} ∧ ∀ z ∈ ball y r, W k z ≤ B := by
    intro y hy
    obtain ⟨r, hr, ball_membership⟩ := nhds_basis_closedBall.mem_iff.1 (h_is_open_2.mem_nhds hy)
    have half_r_s_eq : closedBall y (r / 2) ⊆ closedBall y r := closedBall_subset_closedBall (half_le_self hr.le)
    refine ⟨r / 2, half_pos hr, half_r_s_eq.trans ball_membership, ?_⟩
    have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
    obtain ⟨inclusion_maps_integral_closure_into_val_ideal, bdd_above_witness⟩ := (hw.1.1.mono ball_membership).bddAbove_of_isCompact hK
    obtain ⟨convergent_at_weight, h_bdd_above_image⟩ := hK.bddAbove_image (rho_continuous_on.mono ball_membership)
    refine ⟨max inclusion_maps_integral_closure_into_val_ideal 0, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop convergent_at_weight,
      hs0.eventually (gt_mem_nhds (half_pos hr))] with k from_membership transfer_prop_a
    refine ⟨fun z hz => h_mem_set_3 k ?_, fun z hz => ?_⟩
    · have z_in_closed_ball : z ∈ closedBall y r := half_r_s_eq (ball_subset_closedBall hz)
      exact ⟨ball_membership z_in_closed_ball, (h_bdd_above_image (mem_image_of_mem ρ z_in_closed_ball)).trans_lt from_membership⟩
    · refine weighted_avg_bound hb (h_sqrt_pos_2 k) (le_max_right _ _) fun x hx => ?_
      have hxK : x ∈ closedBall y r := by
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle x z y]
      exact (bdd_above_witness (mem_image_of_mem w hxK)).trans (le_max_left _ _)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := local_uniform_bound_main_multivariable_approximation hH (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hgs.continuousOn phi_comp_i_eq_s.continuousOn
    (fun k => isOpen_interior) non_splitting_chain hest hloc
  obtain ⟨H, σ, hσ, h_diff_on_ball_5, hconv⟩ := (hH n Ω h_is_open_2).2 h homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨H, h_diff_on_ball_5, ?_⟩
  set G : ℕ → complex_vector_main_multivariable_approximation n → ℝ≥0∞ := fun k => {y ∈ Ω | ρ y < k}.indicator
    fun y => ENNReal.ofReal (‖g y - h k y‖ ^ 2 * Real.exp (-(φ y + W k y))) with h_indicator_def
  have ae_measurable_g : ∀ k, AEMeasurable (G (σ k)) (volume.restrict Ω) := by
    intro k
    refine ((aemeasurable_indicator_iff (hopen _).measurableSet).2 ?_).mono_measure Measure.restrict_le_self
    refine ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn ?_) (hopen _).measurableSet
    have w_continuous_on : ContinuousOn (W (σ k)) {y ∈ Ω | ρ y < (σ k : ℕ)} := fun y hy =>
      (rho_lt_bound (σ k) y hy.1 (by linarith [hy.2])).1.continuousAt.continuousWithinAt
    exact (((hgs.continuousOn.mono (sep_subset _ _)).sub ((non_splitting_chain (σ k)).continuousOn.mono (h_mem_set_3 _))).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn ((phi_comp_i_eq_s.continuousOn.mono (sep_subset _ _)).add w_continuous_on).neg)
  have hlim : ∀ y ∈ Ω, Tendsto (fun k => G (σ k) y) atTop
      (𝓝 (ENNReal.ofReal (‖g y - H y‖ ^ 2 * Real.exp (-(w + φ) y)))) := by
    intro y hy
    have sigma_tendsto : Tendsto (fun k => ((σ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun k => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))
        =ᶠ[atTop] fun k => G (σ k) y := by
      filter_upwards [sigma_tendsto.eventually_gt_atTop (ρ y)] with k hk
      exact (indicator_of_mem (show y ∈ {y ∈ Ω | ρ y < (σ k : ℕ)} from ⟨hy, hk⟩)
        (fun y => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))).symm
    refine Tendsto.congr' homogeneous_form_eval_diophantine_approximation_main_2 (ENNReal.tendsto_ofReal ?_)
    have h_tendsto_zero_2 : Tendsto (fun k => s (σ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0.comp hσ.tendsto_atTop, Eventually.of_forall fun k => h_sqrt_pos_2 _⟩
    have h_tendsto_3 : Tendsto (fun k => W (σ k) y) atTop (𝓝 (w y)) := (w_omega_bound.1 y hy).comp h_tendsto_zero_2
    have h_approx_bound_10 : Tendsto (fun k => h (σ k) y) atTop (𝓝 (H y)) := hconv.tendsto_at hy
    have := ((tendsto_const_nhds (x := g y)).sub h_approx_bound_10).norm.pow 2 |>.mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := φ y)).add h_tendsto_3).neg)
    rw [show -(w + φ) y = -(φ y + w y) by simp [add_comm]]
    exact this
  calc top_val Ω (fun y => ‖g y - H y‖ ^ 2) (w + φ) = ∫⁻ y in Ω, liminf (fun k => G (σ k) y) atTop :=
        setLIntegral_congr_fun h_is_open_2.measurableSet fun y hy => ((hlim y hy).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, G (σ k) y) atTop := lintegral_liminf_le' ae_measurable_g
    _ ≤ liminf (fun _ : ℕ => 2 * top_val Ω F (w + φ)) atTop := liminf_le_liminf (Eventually.of_forall fun k => ?_)
    _ = 2 * top_val Ω F (w + φ) := liminf_const _
  calc ∫⁻ y in Ω, G (σ k) y ≤ ∫⁻ y, G (σ k) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in {y ∈ Ω | ρ y < (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) :=
      lintegral_indicator (hopen _).measurableSet _
    _ ≤ ∫⁻ y in interior {y ∈ Ω | ρ y ≤ (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) := lintegral_mono_set (h_mem_set_3 _)
    _ ≤ 2 * top_val Ω F (w + φ) := hest (σ k)

end bounded_height_framework.main_multivariable_approximation
