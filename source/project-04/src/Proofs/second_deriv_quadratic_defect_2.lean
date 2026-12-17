import Proofs.cone_bound_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma local_congruence_quadratic_defect_and_norm_estimates {f g : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation N) :
    complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h'.fderiv_eq]

private lemma quadratic_defect_additive {f g : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : complex_vector_main_multivariable_approximation N) : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma lebesgue_measure_scalar_mult {f : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : complex_vector_main_multivariable_approximation N) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => a * f z) y v = a * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma second_deriv_const_add (f : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N) (a : ℝ) (v : complex_vector_main_multivariable_approximation N) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + a) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h]

private def squared_sine_angle (y z : complex_vector_main_multivariable_approximation N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma norm_sq_eq_2 (z : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation z = ‖toLp 2 z‖ ^ 2 := by
  simp [squared_norm_sum_main_multivariable_approximation, EuclideanSpace.norm_sq_eq]

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (z : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • z) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation z := by
  simp [squared_norm_sum_main_multivariable_approximation, mul_pow, Finset.mul_sum]

private lemma squared_sine_angle_smul_invariant (y z : complex_vector_main_multivariable_approximation N) {c : ℂ} (hc : c ≠ 0) : squared_sine_angle y (c • z) = squared_sine_angle y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [squared_sine_angle, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma squared_sine_angle_self_zero {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : squared_sine_angle y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [squared_sine_angle, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma squared_sine_angle_nonneg (y z : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_sine_angle y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [squared_sine_angle, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma squared_sine_angle_smooth (y : complex_vector_main_multivariable_approximation N) : ContDiffOn ℝ ∞ (squared_sine_angle y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : squared_sine_angle (0 : complex_vector_main_multivariable_approximation N) = fun _ => 1 := by funext z; simp [squared_sine_angle]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have morphism_evaluation_at_points : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma approximate_scalar_multiple_bound {y z : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) (hz : squared_sine_angle y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * squared_norm_sum_main_multivariable_approximation y * squared_sine_angle y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with h_y_def_4
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with z_def_3
  set p := inner ℂ Y Z with poly_map_exists
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [h_y_def_4] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [squared_sine_angle] at hz; linarith
  have morphism_evaluation_at_points : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with h_c_def_4
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [h_y_def_4, z_def_3] using this
  have norm_c_eq : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [h_c_def_4, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, h_c_def_4, div_mul_cancel₀ _ hp]
    norm_cast
  have exp_nilpotent_intertiner : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, norm_c_eq]
    field_simp
    ring
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation y = ‖Y‖ ^ 2 := norm_sq_eq_2 y
  rw [analytic_at_squared_norm]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with hq_def
  have hs : squared_sine_angle y z = 1 - q := rfl
  have integral_valued_implies_bounded_denominator : q ≤ 1 := by linarith [squared_sine_angle_nonneg y z]
  have pos_power_term : 0 < q := by linarith
  have v_le_bound_expr : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [hq_def]
    field_simp
  have log_bound : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ pos_power_term]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := exp_nilpotent_intertiner
    _ = _ := v_le_bound_expr
    _ ≤ _ := log_bound
    _ = _ := by rw [hs]

private lemma finite_min_approximation (hSup : admissible_potential_axioms) (hMin : potential_envelope_existence) (C : kahler_pair N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → complex_vector_main_multivariable_approximation N → ℝ) : (∀ i ∈ s, C.global_good_frame_hypothesis δ (φ i)) →
    ∀ η > 0, ∃ χ, C.global_good_frame_hypothesis δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.cone_set, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, h_chi⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(h_chi z hz).2]
    · linarith [(h_chi z hz).1, hle i hi z hz]

private lemma norm_pos_on_sphere {z : complex_vector_main_multivariable_approximation N} (hz : z ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation z := by
  rw [norm_sq_eq_2]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem main_theorem_main_multivariable_approximation_2 : potential_local_approximation_implication_chain := by
  intro _ h_weight_bound_6 h_regularization height_with_unity_prepended hSup hMin N n C δ ψ y hn hψ hy ideal_restriction_norm_bound
  have hyp : y ∈ C.cone_set := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have homogeneous_scaling_identity : ∀ z ∈ C.cone_set, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.cone_set := fun z hz c hc =>
    (((h_regularization N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : complex_vector_main_multivariable_approximation N, z ≠ 0 → ({0}ᶜ : Set (complex_vector_main_multivariable_approximation N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨h_complexity_nn, h_nonneg_14, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, h_psi_prop_4, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ideal_restriction_norm_bound
  obtain ⟨ρ₂, rho_two_exists, ideal_restriction_norm_bound⟩ := ideal_restriction_norm_bound
  set ρ := min ρ₁ ρ₂ with hρ
  have rho_pos : 0 < ρ := lt_min h_psi_prop_4 rho_two_exists
  have hny : 0 < squared_norm_sum_main_multivariable_approximation y := norm_pos_on_sphere hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * squared_norm_sum_main_multivariable_approximation y)) with hr₂
  have h_r2_pos : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have h_r2_le_half : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have h_r_pos : 0 < r₁ := by positivity
  have box_extension_bound : ∀ z ∈ C.cone_set, squared_sine_angle y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.cone_set ∧ dist (c • z) y < ρ := by
    intro z hz h_cond
    obtain ⟨c, hc, hle⟩ := approximate_scalar_multiple_bound hy0 (h_cond.trans h_r2_le_half)
    refine ⟨c, hc, homogeneous_scaling_identity z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * squared_norm_sum_main_multivariable_approximation y * squared_sine_angle y z ≤ ρ ^ 2 / 2 := by
      calc 2 * squared_norm_sum_main_multivariable_approximation y * squared_sine_angle y z ≤ 2 * squared_norm_sum_main_multivariable_approximation y * (ρ ^ 2 / (4 * squared_norm_sum_main_multivariable_approximation y)) := by
            gcongr; exact h_cond.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have h_smooth_scale_invariant_2 : smooth_scale_invariant (squared_sine_angle y) := ⟨squared_sine_angle_smooth y, fun c z hc => squared_sine_angle_smul_invariant y z hc⟩
  obtain ⟨sc_iterate_predicate, hbg⟩ := (height_with_unity_prepended N n C δ _ h_smooth_scale_invariant_2).2.1
  set σ := h_complexity_nn / (|sc_iterate_predicate| + 1) with sigma_def
  have hσ : 0 < σ := by positivity
  have h_sigma_le : σ ≤ h_complexity_nn := div_le_self h_nonneg_14.le (by linarith [abs_nonneg sc_iterate_predicate])
  have h_sigma_bound_4 : σ * |sc_iterate_predicate| ≤ h_complexity_nn := by
    rw [sigma_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg sc_iterate_predicate]
  set ε := σ * r₁ / 8 with set_eps
  have hε : 0 < ε := by positivity
  obtain ⟨K, h_k_def_2⟩ : ∃ K : Set (complex_vector_main_multivariable_approximation N), K = {z ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation z = 1} ∩ squared_sine_angle y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation z = 1} := (h_regularization N n C.toCone).1
    have hsub : {z ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed K := h_k_def_2 ▸
      ((squared_sine_angle_smooth y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (h_k_def_2 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [h_k_def_2] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := box_extension_bound z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := ideal_restriction_norm_bound (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ cov_prop using hcov
  obtain ⟨t, weighted_sum_bound_sieve_approximation_implications, h_bound_product⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have norm_nonneg_z : z ≠ 0 := by rw [h_k_def_2] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z norm_nonneg_z)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z norm_nonneg_z)
    exact h1.eventually_lt (h2.add continuousAt_const) (cov_prop z hz)
  obtain ⟨χ, hχ, h_chi⟩ := finite_min_approximation hSup hMin C δ hn t Φ (fun i hi => hΦ i (weighted_sum_bound_sieve_approximation_implications i hi)) ε hε
  have h_chi_bound : ∀ z ∈ C.cone_set, r₁ ≤ squared_sine_angle y z → squared_sine_angle y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have quadratic_form_real_part_nonnegativity : 0 < squared_norm_sum_main_multivariable_approximation z := norm_pos_on_sphere hz.1
    have hs : 0 < Real.sqrt (squared_norm_sum_main_multivariable_approximation z) := Real.sqrt_pos.2 quadratic_form_real_part_nonnegativity
    obtain ⟨c, h_c_def_4⟩ : ∃ c : ℂ, c = (((Real.sqrt (squared_norm_sum_main_multivariable_approximation z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [h_c_def_4]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [h_k_def_2]
      refine ⟨⟨homogeneous_scaling_identity z hz c hc, ?_⟩, ?_⟩
      · rw [norm_sq_smul_norm_sq_properties_and_scaling, h_c_def_4, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt quadratic_form_real_part_nonnegativity.le, inv_mul_cancel₀ quadratic_form_real_part_nonnegativity.ne']
      · show squared_sine_angle y (c • z) ∈ Icc r₁ r₂
        rw [squared_sine_angle_smul_invariant y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (h_bound_product hcz)
    have h3 := h_chi i hi (c • z) (homogeneous_scaling_identity z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨term_xgwqno, h_height_bound_5⟩ := (height_with_unity_prepended N n C δ ψ hψ).2.1
  obtain ⟨height_prep_result, height_with_unity⟩ := (height_with_unity_prepended N n C δ χ hχ.1).2.1
  set M := |term_xgwqno| + |height_prep_result| + 4 * ε + ε + 1 with hM
  have omega1_relation : 0 ≤ M := by positivity
  obtain ⟨smoothed_step_function, h_smoothed_exists⟩ : ∃ f : complex_vector_main_multivariable_approximation N → ℝ, f = fun z => Real.smoothTransition ((squared_sine_angle y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have h_smoothed_contdiff : ContDiffOn ℝ ∞ smoothed_step_function {0}ᶜ := h_smoothed_exists ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((squared_sine_angle_smooth y).sub contDiffOn_const).div_const _)
  have smooth_step_nonneg : ∀ z, 0 ≤ smoothed_step_function z := fun z => by rw [h_smoothed_exists]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', h_psi_exists_4⟩ : ∃ f : complex_vector_main_multivariable_approximation N → ℝ, f = fun z => ψ z + σ * squared_sine_angle y z + M * smoothed_step_function z - 4 * ε := ⟨_, rfl⟩
  have h_scale_invariant_2 : smooth_scale_invariant ψ' := by
    refine ⟨h_psi_exists_4 ▸ ((hψ.1.add (contDiffOn_const.mul (squared_sine_angle_smooth y))).add
      (contDiffOn_const.mul h_smoothed_contdiff)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [h_psi_exists_4, h_smoothed_exists]
    simp only [hψ.2 c z hc, squared_sine_angle_smul_invariant y z hc]
  have h_nilpotent_3 : ∀ z ∈ C.cone_set, ψ' z ≤ χ z + ε → C.good_frame_exists δ ψ' z := by
    intro z hz hle
    have hg0 := squared_sine_angle_nonneg y z
    rcases lt_or_ge (squared_sine_angle y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := box_extension_bound z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have h_approx_bound_10 : squared_sine_angle y (c • z) < r₁ := by rw [squared_sine_angle_smul_invariant y z hc]; exact h1
      have h_psi_sub_deriv : ψ (c • z) - h_complexity_nn ≤ ψ' (c • z) := by
        rw [h_psi_exists_4]
        simp only
        have h2 := mul_nonneg hσ.le (squared_sine_angle_nonneg y (c • z))
        have h3 := mul_nonneg omega1_relation (smooth_step_nonneg (c • z))
        have h4 : 4 * ε ≤ h_complexity_nn := by
          rw [set_eps, hr₁]
          nlinarith
        linarith
      have aeval_height_bound_height_valuation_bounds : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * squared_sine_angle y u) + -(4 * ε) := by
        have hcont : ContinuousAt (squared_sine_angle y) (c • z) :=
          (squared_sine_angle_smooth y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const h_approx_bound_10] with u hu
        have h2 : smoothed_step_function u = 0 := by
          rw [h_smoothed_exists]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [h_psi_exists_4]
        simp only [h2]
        ring
      have h_cont_diff_at : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (squared_sine_angle y) (c • z) :=
        ((squared_sine_angle_smooth y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have h_main_hypothesis_2 : ∀ V, C.busemann_retraction_structure (c • z) V →
          complex_hessian_quadratic_form_main_multivariable_approximation ψ' (c • z) V ≤ complex_hessian_quadratic_form_main_multivariable_approximation ψ (c • z) V + h_complexity_nn * normalized_schur_complement (c • z) V := by
        intro V _
        rw [local_congruence_quadratic_defect_and_norm_estimates aeval_height_bound_height_valuation_bounds, second_deriv_const_add,
          quadratic_defect_additive h_cont_diff_at (g := fun u => σ * squared_sine_angle y u) (contDiffAt_const.mul hg2), lebesgue_measure_scalar_mult hg2]
        have hF := (((h_weight_bound_6 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : complex_hessian_quadratic_form_main_multivariable_approximation (squared_sine_angle y) (c • z) V ≤ |sc_iterate_predicate| * normalized_schur_complement (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self sc_iterate_predicate) hF))
        have reduction_coordinate_height_dichotomy : σ * complex_hessian_quadratic_form_main_multivariable_approximation (squared_sine_angle y) (c • z) V ≤ h_complexity_nn * normalized_schur_complement (c • z) V :=
          calc _ ≤ σ * (|sc_iterate_predicate| * normalized_schur_complement (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |sc_iterate_predicate|) * normalized_schur_complement (c • z) V := by ring
            _ ≤ h_complexity_nn * normalized_schur_complement (c • z) V := mul_le_mul_of_nonneg_right h_sigma_bound_4 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' h_psi_sub_deriv h_main_hypothesis_2
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' h_scale_invariant_2 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [h_psi_exists_4] at hle
      simp only at hle
      rcases le_or_gt (squared_sine_angle y z) r₂ with h2 | h2
      · have h3 := h_chi_bound z hz h1 h2
        have h4 : σ * r₁ ≤ σ * squared_sine_angle y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg omega1_relation (smooth_step_nonneg z)
        linarith
      · have h3 : smoothed_step_function z = 1 := by
          rw [h_smoothed_exists]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (h_height_bound_5 z hz).1
        have h5 := (height_with_unity z hz).1
        have reduction_coordinate_height_dichotomy := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have z_sub_x_ne_zero := le_abs_self (χ z)
        have h_sub_ne_zero := le_abs_self term_xgwqno
        have eval_sum_result := le_abs_self height_prep_result
        have hd_one_one := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [hd_one_one.1, h12.2]
  obtain ⟨χ', hχ', h_chi_bound_2⟩ := hMin N n C δ χ ψ' ε hn hε hχ h_scale_invariant_2 h_nilpotent_3
  refine ⟨χ', hχ', ?_⟩
  have h1 := (h_chi_bound_2 y hyp).2
  have hgy : squared_sine_angle y y = 0 := squared_sine_angle_self_zero hy0
  have hsy : smoothed_step_function y = 0 := by
    rw [h_smoothed_exists]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [h_psi_exists_4] at h1
  simp only [hgy, hsy] at h1
  linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
