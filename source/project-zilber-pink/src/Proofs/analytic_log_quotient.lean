import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.analytic_germ_evaluation
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P

open Filter Topology

noncomputable section

namespace analytic_germ_fundamentals

theorem exponential_nonzero_exponential_theta_surjectivity_bounds (u : ℂ) : exp_decay_factor u ≠ 0 := Complex.exp_ne_zero _

theorem add_mul_single_index_vector_analyticity (a b : ℂ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := by
  unfold exp_decay_factor
  rw [mul_add, Complex.exp_add]

theorem exp_mul_eq_pow_analytic_germ_fundamentals (n : ℕ) (u : ℂ) : exp_decay_factor ((n : ℂ) * u) = exp_decay_factor u ^ n := by
  unfold exp_decay_factor
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eventually_near_zero_implies_upper_half_plane {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im → P (exp_decay_factor u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, q_param_norm_formula]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem punctured_eventually_implies_upper_half_plane {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im → P (exp_decay_factor u) := by
  obtain ⟨covering_property_fast_growing_bounds_algebraic, hY⟩ := eventually_near_zero_implies_upper_half_plane (eventually_nhdsWithin_iff.mp hP)
  exact ⟨covering_property_fast_growing_bounds_algebraic, fun u hu => hY u hu (exponential_nonzero_exponential_theta_surjectivity_bounds u)⟩

theorem pow_tendsto_punctured_zero (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendsto_pow_zero_analytic_germ_fundamentals N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem analytic_quotient_dichotomy (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (b_ne_zero_x : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, select_local_pick_structure, h_eventually_eq, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr b_ne_zero_x
  have h_eventually_ne : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := select_local_pick_structure.continuousAt.eventually_ne h_eventually_eq
  by_cases h_z_prop : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h_z_prop] with s hs
    rw [hs, zero_div]
  obtain ⟨p, twisted_action_on_triple, hua, h_eventually_eq_3, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_z_prop
  have w_prime_exists : ∀ᶠ s in 𝓝 (0 : ℂ), twisted_action_on_triple s ≠ 0 := hua.continuousAt.eventually_ne h_eventually_eq_3
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * twisted_action_on_triple s / ub s, ((analyticAt_id.pow d).mul hua).div select_local_pick_structure h_eventually_eq, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_eventually_ne,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h_a4_ne_zero : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / twisted_action_on_triple s, ((analyticAt_id.pow (d + 1)).mul select_local_pick_structure).div hua
      h_eventually_eq_3, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_eventually_ne,
      nhdsWithin_le_nhds w_prime_exists, self_mem_nhdsWithin] with s h1 h2 h3 h_g3_fixed h4
    have h_a4_ne_zero : s ≠ 0 := h4
    refine ⟨by simp [h_a4_ne_zero, h3, h_g3_fixed], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem analytic_logarithm_existence (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ phi_is_nonzero : ℂ → ℂ, AnalyticAt ℂ phi_is_nonzero 0 ∧ ∀ᶠ s in 𝓝 0, exp_decay_factor (phi_is_nonzero s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold exp_decay_factor
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im

theorem upper_half_plane_is_preconnected_analytic_germ_fundamentals : IsPreconnected bounded_coefficient_condition_bounded_growth_radical := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = bounded_coefficient_condition_bounded_growth_radical := by
    ext w
    simp [bounded_coefficient_condition_bounded_growth_radical]
  rwa [e] at h

theorem imag_part_of_real_times_I (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem analytic_function_local_agreement_expansion (hJ1 : galois_sum_bound) (hJ2 : s_unit_equation_bound) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ,
      ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im → L (exp_decay_factor u ^ ((e * m : ℕ+) : ℕ)) = upper_half_part ((e' : ℂ) * u + of_Over_pair φ (exp_decay_factor u)) := by
  obtain ⟨h_intro_56, g_nonzero_tau⟩ := hJ2 (y 0)
  set z0 : ℂ := (h_intro_56 : ℂ) with z0_def
  have norm_nonneg_z : z0 ∈ bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < (h_intro_56 : ℂ).im
    simpa using h_intro_56.im_pos
  have hAn : AnalyticOnNhd ℂ upper_half_part bounded_coefficient_condition_bounded_growth_radical := hJ1.1.1.analyticOnNhd upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane
  have h_upper_half : upper_half_part z0 = y 0 := by rw [z0_def, j_invariant_coeq, g_nonzero_tau]
  have hH : AnalyticAt ℂ (fun t => upper_half_part (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 norm_nonneg_z).comp_of_eq h1 (by simp)).sub analyticAt_const
  have h_alg_indep_apply : upper_half_part (z0 + 0) - y 0 = 0 := by rw [add_zero, h_upper_half, sub_self]
  have kernel_nonzero : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), upper_half_part (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have homogeneous_form_eval_diophantine_approximation_main_2 : upper_half_part =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have q_exists := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const upper_half_plane_is_preconnected_analytic_germ_fundamentals
      norm_nonneg_z homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨covering_property_fast_growing_bounds_algebraic, C, hY⟩ := hJ1.2.2.2.2.2
    set x_var_high : ℝ := max (max covering_property_fast_growing_bounds_algebraic 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : covering_property_fast_growing_bounds_algebraic ≤ x_var_high := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ x_var_high := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ x_var_high := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((x_var_high : ℂ) * Complex.I) ∈ bounded_coefficient_condition_bounded_growth_radical := by
      show 0 < ((x_var_high : ℂ) * Complex.I).im
      rw [imag_part_of_real_times_I]
      linarith
    have hb := (hY ((x_var_high : ℂ) * Complex.I) (by rw [imag_part_of_real_times_I]; exact h1)).2
    rw [q_exists hmem, imag_part_of_real_times_I] at hb
    linarith
  obtain ⟨m0, ψ, hψ, psi_zero_eq, hcomp⟩ := analytic_division_by_another (fun t => upper_half_part (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) h_alg_indep_apply (sub_self _) kernel_nonzero
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (analyticAt_comp_pow ψ hψ m (PNat.ne_zero m))
  refine ⟨0, germ_of_analytic_at_zero _ hφ, Or.inr ?_, ?_⟩
  · rw [germ_of_analytic_eval_at_zero]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), psi_zero_eq, add_zero]
    exact norm_nonneg_z
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = upper_half_part (of_Over_pair (germ_of_analytic_at_zero _ hφ) s) := by
    filter_upwards [(pow_tendsto_punctured_zero _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (germ_of_analytic_eq_near_zero _ hφ),
      nhdsWithin_le_nhds ((tendsto_pow_zero_analytic_germ_fundamentals (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨covering_property_fast_growing_bounds_algebraic, log_height_nonneg_2⟩ := punctured_eventually_implies_upper_half_plane hP
  refine ⟨covering_property_fast_growing_bounds_algebraic, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact log_height_nonneg_2 u hu

theorem inverse_analytic_function_local_expansion (hJ1 : galois_sum_bound) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ,
      ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im → L (exp_decay_factor u ^ ((e * m : ℕ+) : ℕ)) = upper_half_part ((e' : ℂ) * u + of_Over_pair φ (exp_decay_factor u)) := by
  have frobenius_twists_analytic : AnalyticAt ℂ limit_of_frobenius_twists 0 := hJ1.2.2.2.1
  have hI0 : limit_of_frobenius_twists 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨covering_property_fast_growing_bounds_algebraic, C, hY⟩ := hJ1.2.2.2.2.2
  have kernel_nonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), limit_of_frobenius_twists z = 0 := by
    intro hz
    obtain ⟨eigenvalue_condition_pullback, h_r_bound_le_qy⟩ := eventually_near_zero_implies_upper_half_plane hz
    have h1 : covering_property_fast_growing_bounds_algebraic ≤ ((max covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback : ℝ) * Complex.I : ℂ).im := by
      rw [imag_part_of_real_times_I]; exact le_max_left _ _
    have h2 : eigenvalue_condition_pullback ≤ ((max covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback : ℝ) * Complex.I : ℂ).im := by
      rw [imag_part_of_real_times_I]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [h_r_bound_le_qy _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, psi_zero_eq, hcomp⟩ := analytic_division_by_another limit_of_frobenius_twists y frobenius_twists_analytic hy hI0 hy0 kernel_nonzero
  have h_not_eventually_zero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (pow_tendsto_punctured_zero _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, h_psi_orthogonality⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_not_eventually_zero
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := h_psi_orthogonality.self_of_nhds
    rw [psi_zero_eq, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨phi_is_nonzero, phi_bound, hee⟩ := analytic_logarithm_existence w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => phi_is_nonzero (s ^ (m : ℕ))) 0 := analyticAt_comp_pow phi_is_nonzero phi_bound m hm
  refine ⟨k * m, germ_of_analytic_at_zero _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖phi_is_nonzero 0‖ + 1 with hB
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ᶠ t in 𝓝 (0 : ℂ), ‖phi_is_nonzero t‖ < B :=
    phi_bound.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendsto_pow_zero_analytic_germ_fundamentals (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      of_Over_pair (germ_of_analytic_at_zero _ hφ) s = phi_is_nonzero (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      exp_decay_factor (phi_is_nonzero (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      limit_of_frobenius_twists (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖phi_is_nonzero (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (germ_of_analytic_eq_near_zero _ hφ), nhdsWithin_le_nhds (hTm.eventually h_psi_orthogonality),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (pow_tendsto_punctured_zero _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually homogeneous_poly_eval_bound_galois_valuation_analytic_structure)] with s h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    exact ⟨h1, h2, h3, h4, h5.2, reduction_coordinate_height_dichotomy⟩
  obtain ⟨eigenvalue_condition_pullback, h_r_bound_le_qy⟩ := punctured_eventually_implies_upper_half_plane hP
  refine ⟨max (max eigenvalue_condition_pullback 0) (covering_property_fast_growing_bounds_algebraic + B), fun u hu => ?_⟩
  have hu1 : eigenvalue_condition_pullback ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : covering_property_fast_growing_bounds_algebraic + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h_r_bound_le_qy u hu1
  set q := exp_decay_factor u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + of_Over_pair (germ_of_analytic_at_zero _ hφ) q with hz
  have term_ebaknj : exp_decay_factor z = ψ (q ^ (m : ℕ)) := by
    rw [hz, add_mul_single_index_vector_analyticity, exp_mul_eq_pow_analytic_germ_fundamentals, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have h_im_lower_bound_3 : covering_property_fast_growing_bounds_algebraic ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (phi_is_nonzero (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have g_inverse_lipschitz : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have eventually_property_c_at_top : -‖phi_is_nonzero (q ^ (m : ℕ))‖ ≤ (phi_is_nonzero (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z h_im_lower_bound_3).1
  rw [term_ebaknj, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem ratio_approximation_under_hypotheses (hJ1 : galois_sum_bound) (hJ2 : s_unit_equation_bound) : ratio_approximation_by_modular_function := by
  intro a b hb
  obtain ⟨a', ha', bilinear_form_add_left_pointwise_product_bilinear_shift, -⟩ := tov_nonempty a
  obtain ⟨b', hb', hfb, -⟩ := tov_nonempty b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), of_Over_pair a s / of_Over_pair b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds bilinear_form_add_left_pointwise_product_bilinear_shift, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases analytic_quotient_dichotomy a' b' ha' hb' (nonzero_germ_not_locally_zero b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine analytic_function_local_agreement_expansion hJ1 hJ2 (fun s => of_Over_pair a s / of_Over_pair b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine inverse_analytic_function_local_expansion hJ1 (fun s => of_Over_pair a s / of_Over_pair b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end analytic_germ_fundamentals

theorem ratio_approximation_under_hypotheses_alt (hJ1 : galois_sum_bound) (hJ2 : s_unit_equation_bound) : ratio_approximation_by_modular_function := analytic_germ_fundamentals.ratio_approximation_under_hypotheses hJ1 hJ2

theorem matrix_structure_under_hypotheses (hJ1 : galois_sum_bound) (hJ2 : s_unit_equation_bound) : gaussian_sum_period_domain := ⟨valuation_zero_divisor_factorization_result, ratio_approximation_under_hypotheses_alt hJ1 hJ2⟩

theorem ratio_approximation_unconditional : ratio_approximation_by_modular_function := ratio_approximation_under_hypotheses_alt abc_analytic_foundation.J.bad_event_condition_holds abc_analytic_foundation.J.j_hecke_relation_j_invariant_3

theorem place_distance_properties_unconditional : gaussian_sum_period_domain := matrix_structure_under_hypotheses abc_analytic_foundation.J.bad_event_condition_holds abc_analytic_foundation.J.j_hecke_relation_j_invariant_3

end

end abc_analytic_foundation.P
