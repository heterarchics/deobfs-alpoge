import Proofs.hensel_dvr_implications
import Proofs.mean_value_inequality_holomorphic

open MvPolynomial Matrix Filter Topology MeasureTheory

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.gradient_homogeneous_bounds

private lemma homogeneous_form_scaling {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (t : ℂ) (v : Fin 3 → ℂ) : eval (t • v) p = t ^ n * eval v p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    by_contra kernel_nonzero
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero (d := d) (fun h' => kernel_nonzero (by rw [← h']; rfl)))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private lemma gradient_homogeneous_scaling {G : quotient_etale_pderiv_vanishing ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) (t : ℂ) (w : Fin 3 → ℂ) :
    braid_vector G (t • w) = t ^ (δ - 1) • braid_vector G w := by
  funext k
  simp [braid_vector, homogeneous_form_scaling hG.pderiv]

private lemma taylor_series_of_zero {G : quotient_etale_pderiv_vanishing ℂ} {δ : ℕ} (hδ : 3 ≤ δ) (hG : G.IsHomogeneous δ) :
    braid_vector G (0 : Fin 3 → ℂ) = 0 := by
  have h := gradient_homogeneous_scaling hG 0 0
  rw [zero_smul, zero_pow (by omega), zero_smul] at h
  exact h

private lemma gradient_norm_lower_bound_scaled {G : quotient_etale_pderiv_vanishing ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) {m : ℝ}
    (log_height_eq_2 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖braid_vector G w‖)
    {w : Fin 3 → ℂ} (hw : w ≠ 0) (hwG : eval w G = 0) : ‖w‖ ^ (δ - 1) * m ≤ ‖braid_vector G w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℂ := ((‖w‖ : ℝ) : ℂ)⁻¹ with ht
  have alternative_bound_from_bundle_holds : ‖t‖ = ‖w‖⁻¹ := by simp [ht]
  have hu : ‖t • w‖ = 1 := by rw [norm_smul, alternative_bound_from_bundle_holds, inv_mul_cancel₀ hn.ne']
  have huG : eval (t • w) G = 0 := by rw [homogeneous_form_scaling hG, hwG, mul_zero]
  have hg := log_height_eq_2 _ hu huG
  rw [gradient_homogeneous_scaling hG, norm_smul, norm_pow, alternative_bound_from_bundle_holds] at hg
  calc ‖w‖ ^ (δ - 1) * m ≤ ‖w‖ ^ (δ - 1) * (‖w‖⁻¹ ^ (δ - 1) * ‖braid_vector G w‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ‖braid_vector G w‖ := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma eval_polynomial_differentiable {W : ℂ → Fin 3 → ℂ} {s : ℂ} (hW : DifferentiableAt ℂ W s)
    (p : MvPolynomial (Fin 3) ℂ) : DifferentiableAt ℂ (fun t => eval (W t) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (differentiableAt_pi.1 hW i)

private lemma cross_product_differentiable {U V : ℂ → Fin 3 → ℂ} {s : ℂ} (hU : DifferentiableAt ℂ U s)
    (hV : DifferentiableAt ℂ V s) (k : Fin 3) : DifferentiableAt ℂ (fun t => (U t ⨯₃ V t) k) s := by
  have hu := differentiableAt_pi.1 hU
  have frame_derivative_formula := differentiableAt_pi.1 hV
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have g_at_base := frame_derivative_formula 0; have g1 := frame_derivative_formula 1; have g2 := frame_derivative_formula 2
  fin_cases k <;> simp [cross_apply] <;> fun_prop

private lemma punctured_unit_ball_connected : IsConnected {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} := by
  have : {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 0 1 ×ˢ Set.univ) := by
    ext s
    constructor
    · rintro ⟨hs0, hs1⟩
      exact ⟨(‖s‖, s.arg), ⟨⟨norm_pos_iff.2 hs0, hs1⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨p, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Complex.exp_ne_zero, h0.ne']
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h1]
  rw [this]
  exact ((isConnected_Ioo (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

private lemma cross_product_scalar_identity (a b : ℂ) (u v : Fin 3 → ℂ) :
    (a • u) ⨯₃ (a • v + b • u) = (a ^ 2) • (u ⨯₃ v) := by
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

private lemma lim_under_differentiable_bounded {F : ℂ → ℂ} {S : Set ℂ}
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (C : ℝ)
    (hc : ∀ᶠ t in 𝓝[≠] c, t ∈ S ∧ ‖F t‖ ≤ C) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  have hlim : ∀ t ∈ S, limUnder (𝓝[≠] t) F = F t := fun t ht =>
    ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  set V : Set ℂ := {t | t ≠ c → t ∈ S ∧ ‖F t‖ ≤ C}
  have hV : V ∈ 𝓝 c := by
    rw [eventually_nhdsWithin_iff] at hc
    exact hc
  have hd : DifferentiableOn ℂ F (V \ {c}) := fun t ht =>
    (hF t (ht.1 ht.2).1).differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (V \ {c})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (ht.1 ht.2).2
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove hV hd hb).differentiableAt hV
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  by_cases htc : t = c
  · subst htc; simp
  · rw [Function.update_of_ne htc, hlim t (ht htc).1]

private lemma lim_under_differentiable_open {F : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (hc : c ∈ S) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  refine (hF c hc).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hc] with t ht
  exact ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem pi_bound_from_gradient_conditions (δ : ℕ) (hδ : 3 ≤ δ) (G : quotient_etale_pderiv_vanishing ℂ) (hG : G.IsHomogeneous δ) (h_q_2 : nonzero_solution_implies_nonvanishing_jacobian G)
    (m : ℝ) (hm : 0 < m) (log_height_eq_2 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖braid_vector G w‖)
    (W : ℂ → Fin 3 → ℂ) (hW : DifferentiableOn ℂ W {s | s ≠ 0 ∧ ‖s‖ < 1})
    (power_ineq_hy1 : ∀ s, s ≠ 0 → ‖s‖ < 1 → eval (W s) G = 0) (term_agszgt : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ W s ≠ 0)
    (i : Fin 3) (σ₀ : ℂ)
    (log_height_div : ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ j k, (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) * braid_vector G (W s) k =
      (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) * braid_vector G (W s) j)
    (j : Fin 3) (hlim : Tendsto (fun s => (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) / braid_vector G (W s) j)
      (𝓝[≠] 0) (𝓝 σ₀))
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | s ≠ 0 ∧ ‖s‖ < 1})
    (height_bound_with_discriminant_height_and_lattice_definitions : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ h s ≠ 0)
    (hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 → h s ≠ 0 → h t ≠ 0 →
      W s ≠ 0 → W t ≠ 0 → W s ⨯₃ W t = 0 → s = t)
    (ha_applied : holomorphic_polynomial_eval) :
    Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ := by
  classical
  rcases eq_or_ne σ₀ 0 with hσ | hσ
  · simp only [hσ, norm_zero]
    norm_num
  set punctured_unit_ball : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ < 1} with derivation_extra
  have basic_open_set_2 : IsOpen punctured_unit_ball := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have analytic_on_nhds : AnalyticOnNhd ℂ W punctured_unit_ball := hW.analyticOnNhd basic_open_set_2
  have h_analytic_on_nhd : AnalyticOnNhd ℂ h punctured_unit_ball := hh.analyticOnNhd basic_open_set_2
  have deriv_analytic : AnalyticOnNhd ℂ (deriv W) punctured_unit_ball := analytic_on_nhds.deriv
  set P : Fin 3 → ℂ → ℂ := fun k s => (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) with hP
  set Q : Fin 3 → ℂ → ℂ := fun k s => braid_vector G (W s) k with hQ
  set F : ℂ → ℂ := fun s => if hs : ∃ k, Q k s ≠ 0 then P hs.choose s / Q hs.choose s else 0 with h_theta_zero_linear
  have hF : ∀ s ∈ punctured_unit_ball, ∀ k, Q k s ≠ 0 → F s = P k s / Q k s := by
    intro s hs k hk
    have hex : ∃ k, Q k s ≠ 0 := ⟨k, hk⟩
    simp only [h_theta_zero_linear, hex, ↓reduceDIte]
    have h1 := log_height_div s hs.1 hs.2 hex.choose k
    rw [div_eq_div_iff hex.choose_spec hk]
    simpa [hP, hQ] using h1
  have hQW : ∀ s ∈ punctured_unit_ball, W s ≠ 0 → ∃ k, Q k s ≠ 0 := by
    intro s hs hWs
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h1 := gradient_norm_lower_bound_scaled hG log_height_eq_2 hWs (power_ineq_hy1 s hs.1 hs.2)
    have h2 : braid_vector G (W s) = 0 := funext hc
    rw [h2, norm_zero] at h1
    have : 0 < ‖W s‖ ^ (δ - 1) * m := by have := norm_pos_iff.2 hWs; positivity
    linarith
  have h_log_height_nonneg_2 : ∀ s k, W s = 0 → Q k s = 0 := by
    intro s k hs
    simp [hQ, hs, taylor_series_of_zero hδ hG]
  have p_eq_f_times_q : ∀ s ∈ punctured_unit_ball, W s ≠ 0 → ∀ k, P k s = F s * Q k s := by
    intro s hs hWs k
    by_cases hk : Q k s = 0
    · obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hQW s hs hWs
      have h1 := log_height_div s hs.1 hs.2 k drop_first_var_aeval
      have : P k s * Q drop_first_var_aeval s = 0 := by
        have h_coeff_eq_15 : P k s * Q drop_first_var_aeval s = P drop_first_var_aeval s * Q k s := h1
        rw [h_coeff_eq_15, hk, mul_zero]
      rw [hk, mul_zero]
      exact (mul_eq_zero.1 this).resolve_right transition_matrix_existence
    · rw [hF s hs k hk, div_mul_cancel₀ _ hk]
  have nonzero_cond : ∀ s ∈ punctured_unit_ball, W s ≠ 0 →
      ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) / m ^ 2 := by
    intro s hs hWs
    have hn : 0 < ‖W s‖ := norm_pos_iff.2 hWs
    have h_intro_59 := gradient_norm_lower_bound_scaled hG log_height_eq_2 hWs (power_ineq_hy1 s hs.1 hs.2)
    have h_find_spec : ‖fun k => P k s‖ ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      simp only [hP, norm_mul, norm_pow]
      exact mul_le_mul (norm_le_pi_norm _ k)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _) (by positivity) (by positivity)
    have h_intro_var_48 : (fun k => P k s) = F s • braid_vector G (W s) :=
      funext fun k => by simp [p_eq_f_times_q s hs hWs k, hQ]
    rw [h_intro_var_48, norm_smul] at h_find_spec
    have hpos : 0 < ‖W s‖ ^ (δ - 3) := by positivity
    have key : ‖F s‖ * (‖W s‖ ^ 2 * m) ≤ ‖W s ⨯₃ deriv W s‖ := by
      have h1 : ‖F s‖ * (‖W s‖ ^ (δ - 1) * m) ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) :=
        (mul_le_mul_of_nonneg_left h_intro_59 (norm_nonneg _)).trans h_find_spec
      have he : ‖W s‖ ^ (δ - 1) = ‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) := by
        rw [← pow_add]; congr 1; omega
      rw [he] at h1
      have h2 : ‖F s‖ * (‖W s‖ ^ 2 * m) * ‖W s‖ ^ (δ - 3) ≤
          ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
        calc _ = ‖F s‖ * (‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) * m) := by ring
          _ ≤ _ := h1
      exact le_of_mul_le_mul_right h2 hpos
    have hd : 0 < ‖W s‖ ^ 2 * m := by positivity
    have spectrum_map_composition_2 : ‖F s‖ ≤ ‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m) := (le_div_iff₀ hd).2 key
    calc ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) spectrum_map_composition_2 2
      _ = _ := by field_simp
  set S : Set ℂ := {s | s ∈ punctured_unit_ball ∧ W s ≠ 0} with hS
  have w_is_open : IsOpen S :=
    hW.continuousOn.isOpen_inter_preimage basic_open_set_2 (isOpen_compl_singleton (x := (0 : Fin 3 → ℂ)))
  have h_exists_f_3 : ∀ t ∈ S, DifferentiableAt ℂ F t := by
    intro t ht
    obtain ⟨k, hk⟩ := hQW t ht.1 ht.2
    have h_tendsto_3 : DifferentiableAt ℂ W t := (analytic_on_nhds t ht.1).differentiableAt
    have lift_in_ideal_power : DifferentiableAt ℂ (deriv W) t := (deriv_analytic t ht.1).differentiableAt
    have h_divides : DifferentiableAt ℂ (P k) t :=
      (cross_product_differentiable h_tendsto_3 lift_in_ideal_power k).mul ((differentiableAt_pi.1 h_tendsto_3 i).pow _)
    have hq_exists : DifferentiableAt ℂ (Q k) t := by
      simp only [hQ, braid_vector]
      exact eval_polynomial_differentiable h_tendsto_3 _
    refine (h_divides.div hq_exists hk).congr_of_eventuallyEq ?_
    filter_upwards [basic_open_set_2.mem_nhds ht.1, hq_exists.continuousAt.eventually_ne hk] with u hu q_le_u
    exact hF u hu k q_le_u
  set size_bound_condition_good_triples_height : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) F with chi_in_weighted_set
  have f_eval_zero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_unit_ball := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs1
    exact ⟨hs, by simpa using hs1⟩
  have h_measure_bound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P j s / Q j s ≠ 0 := hlim.eventually_ne hσ
  have h_tendsto_zero_3 : Tendsto F (𝓝[≠] 0) (𝓝 σ₀) := by
    refine hlim.congr' ?_
    filter_upwards [f_eval_zero, h_measure_bound] with s hs hn
    have hq : Q j s ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    exact (hF s hs j hq).symm
  have size_bound_eq_sigma0 : size_bound_condition_good_triples_height 0 = σ₀ := h_tendsto_zero_3.limUnder_eq
  have h_eventually_bound : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ S ∧ ‖F t‖ ≤ ‖σ₀‖ + 1 := by
    filter_upwards [f_eval_zero, h_measure_bound, h_tendsto_zero_3.eventually (Metric.closedBall_mem_nhds σ₀ one_pos)]
      with t ht hn hb
    have hq : Q j t ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    refine ⟨⟨ht, fun hw => hq (h_log_height_nonneg_2 t j hw)⟩, ?_⟩
    rw [dist_eq_norm] at hb
    have := norm_sub_norm_le (F t) σ₀
    linarith
  have h_min_image_exists : ∀ s1 ∈ punctured_unit_ball, W s1 = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] s1, t ∈ S ∧ ‖F t‖ ≤ C := by
    intro s1 hs1 _
    have hnot : ¬ ∀ᶠ z in 𝓝 s1, W z = 0 := by
      intro homogeneous_form_eval_diophantine_approximation_main_2
      obtain ⟨s, hs0, h_s1_ne_zero, hWs⟩ := term_agszgt
      exact hWs (analytic_on_nhds.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        punctured_unit_ball_connected.isPreconnected hs1 homogeneous_form_eval_diophantine_approximation_main_2 ⟨hs0, h_s1_ne_zero⟩)
    obtain ⟨n, g, hg, hg0, h_first_5⟩ := (analytic_on_nhds s1 hs1).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
    have homogeneous_poly_deriv_at_zero : ∀ᶠ z in 𝓝 s1, deriv W z =
        (z - s1) ^ n • deriv g z + ((n : ℂ) * (z - s1) ^ (n - 1) * 1) • g z := by
      filter_upwards [h_first_5.eventually_nhds, hg.eventually_analyticAt] with z hz h_cond
      have hd := (((hasDerivAt_id' z).sub_const s1).pow n).smul h_cond.differentiableAt.hasDerivAt
      exact (hd.congr_of_eventuallyEq hz).deriv
    set L : ℂ → ℝ := fun z => ‖g z ⨯₃ deriv g z‖ ^ 2 / ‖g z‖ ^ 4 with hL
    have hLc : ContinuousAt L s1 := by
      have hgd := hg.differentiableAt
      have h_extract := hg.deriv.differentiableAt
      have hc : ContinuousAt (fun z => g z ⨯₃ deriv g z) s1 :=
        (differentiableAt_pi.2 fun k => cross_product_differentiable hgd h_extract k).continuousAt
      exact ((hc.norm.pow 2).div (hgd.continuousAt.norm.pow 4)
        (pow_ne_zero _ (norm_ne_zero_iff.2 hg0)))
    have h_good_structure_bound : ∀ᶠ z in 𝓝 s1, L z < L s1 + 1 :=
      hLc.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨(L s1 + 1) / m ^ 2 + 1, ?_⟩
    have hopen : ∀ᶠ z in 𝓝[≠] s1, z ∈ punctured_unit_ball := nhdsWithin_le_nhds (basic_open_set_2.mem_nhds hs1)
    filter_upwards [self_mem_nhdsWithin, hopen, nhdsWithin_le_nhds h_first_5, nhdsWithin_le_nhds homogeneous_poly_deriv_at_zero,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0), nhdsWithin_le_nhds h_good_structure_bound]
      with z hz h_fixed_point h_final_8 det_nonzero_2 h_cond ps_eq_z
    have ha : (z - s1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    have h_wz_ne_zero : W z ≠ 0 := by rw [h_final_8]; exact smul_ne_zero ha h_cond
    refine ⟨⟨h_fixed_point, h_wz_ne_zero⟩, ?_⟩
    have is_homogeneous_2 : ‖W z ⨯₃ deriv W z‖ ^ 2 / ‖W z‖ ^ 4 = L z := by
      rw [det_nonzero_2, h_final_8, cross_product_scalar_identity]
      have hna : ‖(z - s1) ^ n‖ ≠ 0 := norm_ne_zero_iff.2 ha
      simp only [hL, norm_smul, norm_pow] at hna ⊢
      field_simp
    have hb := nonzero_cond z h_fixed_point h_wz_ne_zero
    rw [is_homogeneous_2] at hb
    have hb2 : ‖F z‖ ^ 2 ≤ (L s1 + 1) / m ^ 2 :=
      hb.trans (div_le_div_of_nonneg_right ps_eq_z.le (by positivity))
    nlinarith [sq_nonneg (‖F z‖ - 1)]
  have h_diff_on_ball : DifferentiableOn ℂ size_bound_condition_good_triples_height (Metric.ball 0 (1 / 20)) := by
    intro s hs
    have hs1 : ‖s‖ < 1 := by
      have : ‖s‖ < 1 / 20 := by simpa using hs
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : s = 0
    · subst h0
      exact lim_under_differentiable_bounded h_exists_f_3 _ h_eventually_bound
    by_cases hWs : W s = 0
    · obtain ⟨C, hC⟩ := h_min_image_exists s ⟨h0, hs1⟩ hWs
      exact lim_under_differentiable_bounded h_exists_f_3 C hC
    · exact lim_under_differentiable_open w_is_open h_exists_f_3 ⟨⟨h0, hs1⟩, hWs⟩
  set U : Set ℂ := {s | s ∈ S ∧ ‖s‖ < 1 / 20 ∧ h s ≠ 0} with hU
  have hUopen : IsOpen U := by
    have h1 : IsOpen (S ∩ Metric.ball (0 : ℂ) (1 / 20)) := w_is_open.inter Metric.isOpen_ball
    have h2 := (hh.continuousOn.mono (fun s (hs : s ∈ S ∩ Metric.ball (0 : ℂ) (1 / 20)) => hs.1.1)
      ).isOpen_inter_preimage h1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h2 using 1
    ext s
    simp only [hU, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto
  have h_ideal_membership_5 : volume (Metric.ball (0 : ℂ) (1 / 20) \ U) = 0 := by
    have s_comp_c_eq : (W ⁻¹' {0} ∩ punctured_unit_ball).Countable := by
      obtain ⟨s, hs0, hs1, hWs⟩ := term_agszgt
      have := analytic_on_nhds.preimage_zero_mem_codiscreteWithin hWs ⟨hs0, hs1⟩ punctured_unit_ball_connected
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hch : (h ⁻¹' {0} ∩ punctured_unit_ball).Countable := by
      obtain ⟨s, hs0, hs1, h_total_degree⟩ := height_bound_with_discriminant_height_and_lattice_definitions
      have := h_analytic_on_nhd.preimage_zero_mem_codiscreteWithin h_total_degree ⟨hs0, hs1⟩ punctured_unit_ball_connected
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hsub : Metric.ball (0 : ℂ) (1 / 20) \ U ⊆ {0} ∪ (W ⁻¹' {0} ∩ punctured_unit_ball) ∪ (h ⁻¹' {0} ∩ punctured_unit_ball) := by
      rintro s ⟨hs, hsU⟩
      have hs' : ‖s‖ < 1 / 20 := by simpa using hs
      by_cases h0 : s = 0
      · exact Or.inl (Or.inl h0)
      have hD : s ∈ punctured_unit_ball := ⟨h0, by linarith⟩
      by_cases hWs : W s = 0
      · exact Or.inl (Or.inr ⟨hWs, hD⟩)
      by_cases h_total_degree : h s = 0
      · exact Or.inr ⟨h_total_degree, hD⟩
      exact absurd ⟨⟨hD, hWs⟩, hs', h_total_degree⟩ hsU
    exact measure_mono_null hsub
      ((((Set.countable_singleton (0 : ℂ)).union s_comp_c_eq).union hch).measure_zero volume)
  have hA := ha_applied δ G U W (by omega) hG h_q_2 hUopen (hW.mono fun s hs => hs.1.1) (by
    intro s hs
    refine ⟨power_ineq_hy1 s hs.1.1.1 hs.1.1.2, hs.1.2, fun s' hs' hc => ?_⟩
    exact hinj s s' hs.1.1.1 hs.2.1 hs'.1.1.1 hs'.2.1 hs.2.2 hs'.2.2 hs.1.2 hs'.1.2 hc)
  have h1 := mean_value_inequality.mean_value_inequality_ball_mean_value_inequality_2 (f := size_bound_condition_good_triples_height) (r := 1 / 20) (by norm_num) h_diff_on_ball
  rw [size_bound_eq_sigma0] at h1
  have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (1 / 20), ENNReal.ofReal (‖size_bound_condition_good_triples_height s‖ ^ 2) ≤
      ∫⁻ s in U, ENNReal.ofReal (‖size_bound_condition_good_triples_height s‖ ^ 2) := by
    calc _ ≤ ∫⁻ s in U ∪ (Metric.ball (0 : ℂ) (1 / 20) \ U), ENNReal.ofReal (‖size_bound_condition_good_triples_height s‖ ^ 2) :=
          lintegral_mono_set fun s hs => by
            by_cases hsU : s ∈ U
            · exact Or.inl hsU
            · exact Or.inr ⟨hs, hsU⟩
      _ ≤ _ := lintegral_union_le _ _ _
      _ = _ := by rw [setLIntegral_measure_zero _ _ h_ideal_membership_5, add_zero]
  have h3 : ∫⁻ s in U, ENNReal.ofReal (‖size_bound_condition_good_triples_height s‖ ^ 2) ≤ ∫⁻ s in U,
      ENNReal.ofReal (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) * ENNReal.ofReal (1 / m ^ 2) := by
    refine setLIntegral_mono' hUopen.measurableSet fun s hs => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have size_bound_eq : size_bound_condition_good_triples_height s = F s :=
      ((h_exists_f_3 s hs.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [size_bound_eq, ← div_eq_mul_one_div]
    exact nonzero_cond s hs.1.1 hs.1.2
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h3
  have h4 := h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hA zero_le)))
  have h5 : (100 * (δ : ENNReal)) * ENNReal.ofReal (1 / m ^ 2) =
      ENNReal.ofReal (100 * δ * (1 / m ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have exponential_inverse_for_level_two : 0 < m ^ 2 := by positivity
  calc Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ * (1 / m ^ 2) * m ^ 2 :=
        mul_le_mul_of_nonneg_right h4 exponential_inverse_for_level_two.le
    _ = 100 * δ := by field_simp

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.gradient_homogeneous_bounds
