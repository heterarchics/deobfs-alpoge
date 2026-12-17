import Proofs.viscosity_solution_equiv
import Proofs.strict_subharmonicity
import Proofs.ball_covering_complex
import Proofs.quadratic_form_complex_ext
import Proofs.smooth_cutoff_function
import Proofs.quadratic_defect_integral

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private lemma hessian_scalar_mul (hL : second_derivative_axioms) {f : complex_vector_main_multivariable_approximation n → ℝ} {z : complex_vector_main_multivariable_approximation n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation (fun x => m * f x) z u = m * complex_hessian_quadratic_form_main_multivariable_approximation f z u := by
  have h := hL.2.2.1 (complex_vector_main_multivariable_approximation n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma convexity_scalar_mul_subset {Ω Ω' : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ} {m : ℝ} (hw : subharmonic_on_domain Ω w)
    (sym_implies : Ω' ⊆ Ω) (hm : 0 ≤ m) : subharmonic_on_domain Ω' (fun z => m * w z) := by
  obtain ⟨⟨h_upper_semicontinuous, hlb⟩, h_sieve_weight⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v boolean_component_weight => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((h_upper_semicontinuous x (sym_implies hx)).mono sym_implies) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (sym_implies hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := h_sieve_weight y v (fun ζ hζ => sym_implies (boolean_component_weight ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma integral_cover_bound {N : ℕ} {f : complex_vector_main_multivariable_approximation n → ENNReal} {B : Set (complex_vector_main_multivariable_approximation n)}
    {p : Fin N → complex_vector_main_multivariable_approximation n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases kernel_nonzero : (B ∩ ball (p j) t).Nonempty
          · exact hloc j kernel_nonzero
          · rw [not_nonempty_iff_eq_empty.1 kernel_nonzero, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma cutoff_function_estimate (hH : cauchy_integral_torus) {χ : complex_vector_main_multivariable_approximation n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (complex_vector_main_multivariable_approximation n)} {y : complex_vector_main_multivariable_approximation n} {H : complex_vector_main_multivariable_approximation n → ℂ}
    {W V : complex_vector_main_multivariable_approximation n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (h_iterated_derivations : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (h_diff_on_ball_5 : DifferentiableOn ℂ H (ball y (R * s)))
    (h_integral_bound_4 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (h_norm_bound_15 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : complex_vector_main_multivariable_approximation n → ℂ, compact_support_test_function U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      top_val U (fun z => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g z (standard_basis_vector_main_multivariable_approximation j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ top_val U (fun z => ‖g z‖ ^ 2) W := by
  have h_pos_product_2 : 0 < R * s := by positivity
  have h_analytic_on_nhd : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H h_diff_on_ball_5).1
  obtain ⟨alg_elem_in_bot_over_alg_closed, h_cutoff_est, h_analytic_est, h_estimate_2, hgd⟩ := smooth_cutoff_function.cutoff_analytic_estimates hχ h1 hsupp hK h_pos_product_2 h_analytic_on_nhd
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨alg_elem_in_bot_over_alg_closed, h_cutoff_est, h_analytic_est.trans hU⟩, h_analytic_est, ?_, ?_⟩
  · have h_log_height_nonneg : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have existence_special_eigenvector : ∀ z, ENNReal.ofReal ((squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (standard_basis_vector_main_multivariable_approximation j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with h_radius_bound_2
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [h_radius_bound_2.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have h_z_in_ball : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [h_radius_bound_2.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have one_le_h := h_norm_bound_15 z h_z_in_ball (by rw [mul_assoc]; exact h_radius_bound_2.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (standard_basis_vector_main_multivariable_approximation j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [top_val]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => existence_special_eigenvector z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul h_log_height_nonneg]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [top_val]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine h_integral_bound_4.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have coordinate_satisfies_H : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le h_iterated_derivations
        _ = δ * (R * s) := by ring
    have h_coord : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [h_estimate_2 z coordinate_satisfies_H]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z h_coord))) (sq_nonneg _)

private lemma algebraic_inequality_param {integral_valuation_lift Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (v_le_bound_expr : integral_valuation_lift * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    integral_valuation_lift * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : integral_valuation_lift * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (integral_valuation_lift * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right v_le_bound_expr (by positivity)

private lemma parameter_existence_main_multivariable_approximation (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, h_e_def_2⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have h_e_eq_zero : 0 < E := by
    rw [h_e_def_2]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, h_r_exists⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have r_ge_four : 4 ≤ R := (le_max_left _ _).trans h_r_exists
  have r_nonneg : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have h_iterated_derivations : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans h_r_exists
    rw [div_le_iff₀ hδ] at h
    linarith
  have r_sigma_pos : 0 < R * σ := mul_pos r_nonneg hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), r_ge_four, h_iterated_derivations,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with tau_def_proof
    have h_pow_ge_one : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have valuation_compat : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have e_le_tau_pow : E ≤ τ * R ^ (2 * n) := by
      rw [h_e_def_2, tau_def_proof, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have prime_ideal_div_tools : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h_exp_decay_bound : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [ha_def_2]
      have := mul_le_mul_of_nonneg_left prime_ideal_div_tools hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right e_le_tau_pow (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have g_nonzero_tau : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have reduction_coordinate_height_dichotomy : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem main_result_15 : prop_implication_chain_h_main_multivariable_approximation := by
  intro hL hH hP local_smoothness h_last_hyp_3 h_reg_cond all_evals_vanish aux_hypothesis h_intro_var_16 h_intro_var2 n y₀ r b c w hn hr hc hw hb hd
  have h_subharmonic_2 : subharmonic_on_domain (ball y₀ r) w := strict_subharmonicity.strict_subharmonicity_conclusion hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, h_rho_exists⟩ := local_smoothness n
  have h_ball_image := h_rho_exists (ball y₀ r) w ρ isOpen_ball h_subharmonic_2 hρ
  obtain ⟨Λ₀, hG⟩ := all_evals_vanish n y₀ r b w ρ hr h_subharmonic_2 hb hρ
  generalize h_zero : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), mollified_function_value ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ₀} = G at hG
  have measurable_g : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      mollified_function_value ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← h_zero] at ha
    exact ha
  obtain ⟨Λ, h_lambda_def⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have one_le_lambda : 1 ≤ Λ := h_lambda_def ▸ le_max_right _ _
  have le_max_left_3 : Λ₀ ≤ Λ := h_lambda_def ▸ le_max_left _ _
  have h_norm_nonzero : 0 < Λ := by linarith
  obtain ⟨l, h_l_eq⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have h_last_bound : 0 < l := by rw [h_l_eq]; positivity
  have second_deriv_bound : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (mollified_function_value ρ s w) z ∧ w z ≤ mollified_function_value ρ s w z ∧
      ∀ u, l * squared_norm_sum_main_multivariable_approximation u ≤ complex_hessian_quadratic_form_main_multivariable_approximation (mollified_function_value ρ s w) z u ∧ complex_hessian_quadratic_form_main_multivariable_approximation (mollified_function_value ρ s w) z u ≤ Λ * squared_norm_sum_main_multivariable_approximation u := by
    intro s hs z hz pred_trace
    obtain ⟨hcd, hle, -⟩ := h_ball_image.2 s hs z hz
    have det_bound_divisibility := h_last_hyp_3 n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := h_reg_cond n _ z c hc (hcd.of_le (by simp)) det_bound_divisibility
    refine ⟨hcd, hle, fun u => ⟨h_l_eq ▸ h2 Λ pred_trace u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right pred_trace (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := aux_hypothesis n
  obtain ⟨σ, sigma_def⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have h_sigma_exists_2 : 0 < σ := by rw [sigma_def]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := sigma_def ▸ min_le_left _ _
  have h_kappa_bound : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := sigma_def ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := h_intro_var_16 n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, h_cutoff_support, hχ, -, h1, hsupp, hK⟩ := smooth_cutoff_function.smooth_cutoff_function_exists n
  obtain ⟨c', hc', h_remainder_9⟩ := h_intro_var2 n G hG
  intro integral_valuation_lift
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, r_ge_four, h_iterated_derivations, g_nonzero_tau, hτ1, h_scaling_2, h_scaling_factor, v_le_bound_expr⟩ := parameter_existence_main_multivariable_approximation hn
    (Y := integral_valuation_lift * (n * h_cutoff_support ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := integral_valuation_lift + 1) (by positivity) hβ h_sigma_exists_2 hc'
    (by have := integral_valuation_lift.2; linarith) hδ
  have r_nonneg : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := finite_ball_covering_2.finite_ball_covering n (2 * R) (by linarith)
  refine ⟨τ, ⟨g_nonzero_tau, hτ1⟩, ?_⟩
  have aeval_homogeneous_scaling_span_integrality_transcendence : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using aeval_homogeneous_scaling_span_integrality_transcendence.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos r_nonneg (div_pos h_sigma_exists_2 (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (h_remainder_9 (1 / (2 * R)) (by positivity)), aeval_homogeneous_scaling_span_integrality_transcendence.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m p_eq_maximal_ideal h_bound_cond_2 hm1
  generalize h_sigma_over_sqrt_m : σ / √(m : ℝ) = s at p_eq_maximal_ideal h_bound_cond_2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := h_sigma_over_sqrt_m ▸ div_pos h_sigma_exists_2 (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← h_sigma_over_sqrt_m, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have s_lt_r_bound : s < r / 100 := h_bound_cond_2.trans_le (min_le_left _ _)
  have h_rs_bound : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := h_bound_cond_2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have h_pos_product_2 : 0 < R * s := mul_pos r_nonneg hs0
  have lin_ineq : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, h_y_property, hdisj, h_second_component_11⟩ := p_eq_maximal_ideal
  have half_r_s_eq : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have box_extension_bound : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (measurable_g a ha).1
    refine ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((measurable_g a ha).2 s ⟨hs0, s_lt_r_bound⟩).2 z hz).trans le_max_left_3
  have ball_integral_bound : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * mollified_function_value ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (measurable_g a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine integral_exp_curvature_bounds.integral_exp_bound_integral_exp_curvature_bounds_2 hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * mollified_function_value ρ s w z) (L := m * Λ) hs0 (by positivity)
      (convexity_scalar_mul_subset h_subharmonic_2 hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, pred_trace⟩ := box_extension_bound a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := second_deriv_bound s hs0 z hcz pred_trace
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [hessian_scalar_mul hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := box_extension_bound a ha z hz'
      exact mul_le_mul_of_nonneg_left (h_ball_image.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((measurable_g a ha).2 s ⟨hs0, s_lt_r_bound⟩).1
      have h1 : (m : ℝ) * (mollified_function_value ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * mollified_function_value ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (mollified_function_value ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := h_kappa_bound
  have h_compact_support_exists : ∀ i : Fin k, ∃ g : complex_vector_main_multivariable_approximation n → ℂ, compact_support_test_function (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (integral_valuation_lift : ENNReal) * top_val (ball y₀ r) (fun z => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g z (standard_basis_vector_main_multivariable_approximation j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * top_val (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have dist_lt_half_r : dist (y i) y₀ < r / 2 := (measurable_g _ (h_y_property i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * mollified_function_value ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * squared_norm_sum_main_multivariable_approximation u ≤ s ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation (fun x => (m : ℝ) * mollified_function_value ρ s w x) z u ∧
          s ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation (fun x => (m : ℝ) * mollified_function_value ρ s w x) z u ≤ σ ^ 2 * Λ * squared_norm_sum_main_multivariable_approximation u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := h_second_component_11 i z hz
      rw [half_r_s_eq] at hza
      obtain ⟨hcz, pred_trace⟩ := box_extension_bound a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := second_deriv_bound s hs0 z hcz pred_trace
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [hessian_scalar_mul hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * complex_hessian_quadratic_form_main_multivariable_approximation (mollified_function_value ρ s w) z u) = σ ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation (mollified_function_value ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, h_diff_on_ball_5, h_integral_bound_4, h_norm_bound_15⟩ := quadratic_form_complex_extension.complex_extension_with_gaussian_bound hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * mollified_function_value ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (h_ball_image.2 s hs0 z hcz).2.1 hm0.le
    have existence_special_eigenvector : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * mollified_function_value ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz h_extra_39
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact h_extra_39
      have exp_nilpotent_intertiner : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (h_norm_bound_15 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (le_max_right _ _)))
    obtain ⟨g, h_cutoff_estimate, h_analytic_est, h_fourth_component_5, cutoff_estimate⟩ := cutoff_function_estimate hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * mollified_function_value ρ s w x) hs0 r_ge_four h_iterated_derivations
      (by positivity) hcb h_diff_on_ball_5 h_integral_bound_4 existence_special_eigenvector hWV
    refine ⟨g, h_cutoff_estimate, h_analytic_est, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * mollified_function_value ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine integral_cover_bound hp fun j kernel_nonzero => ?_
      obtain ⟨z, coordinate_satisfies_H, hz2⟩ := kernel_nonzero
      obtain ⟨a, ha, hza⟩ := h_second_component_11 i z coordinate_satisfies_H
      rw [half_r_s_eq] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (ball_integral_bound a ha)
    have h_integral_bound_2 : (integral_valuation_lift : ℝ) * (n * h_cutoff_support ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (integral_valuation_lift : ℝ) * (n * h_cutoff_support ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = integral_valuation_lift * (n * h_cutoff_support ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ integral_valuation_lift * (n * h_cutoff_support ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := v_le_bound_expr
    calc (integral_valuation_lift : ENNReal) * top_val (ball y₀ r) (fun z => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g z (standard_basis_vector_main_multivariable_approximation j))
          (fun z => (m : ℝ) * w z)
        ≤ (integral_valuation_lift : ENNReal) * (ENNReal.ofReal (n * h_cutoff_support ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact h_fourth_component_5.trans (by gcongr)
      _ = ENNReal.ofReal ((integral_valuation_lift : ℝ) * (n * h_cutoff_support ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (algebraic_inequality_param hs0 r_nonneg hms h_integral_bound_2)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * top_val (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using h_compact_support_exists
  have hw0 : (m : ℝ) • (w + τ • (0 : complex_vector_main_multivariable_approximation n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have r_sigma_pos : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (integral_valuation_lift : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (integral_valuation_lift : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = integral_valuation_lift * τ * (R * σ) ^ (2 * n) := by
            rw [← r_sigma_pos]; ring
        _ ≤ (integral_valuation_lift + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := h_scaling_factor
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (measurable_g _ (h_y_property i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact h_scaling_2
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end bounded_height_framework.main_multivariable_approximation
