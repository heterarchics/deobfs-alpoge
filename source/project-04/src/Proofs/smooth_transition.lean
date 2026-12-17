import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace smooth_transition_function

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation)

def smoothed_step_function (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma has_deriv_at_smooth_transition (x : ℝ) : HasDerivAt smoothed_step_function (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_eq_smooth_transition : deriv smoothed_step_function = Real.smoothTransition :=
  funext fun x => (has_deriv_at_smooth_transition x).deriv

lemma smooth_transition_cont_diff : ContDiff ℝ ∞ smoothed_step_function := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (has_deriv_at_smooth_transition x).differentiableAt, ?_⟩
  rw [deriv_eq_smooth_transition]
  exact Real.smoothTransition.contDiff

lemma smooth_transition_zero_leq_zero {x : ℝ} (hx : x ≤ 0) : smoothed_step_function x = 0 := by
  unfold smoothed_step_function
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma smooth_transition_nonneg (x : ℝ) : 0 ≤ smoothed_step_function x := by
  rcases le_total x 0 with hx | hx
  · rw [smooth_transition_zero_leq_zero hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma smooth_transition_lower_bound {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ smoothed_step_function x := by
  unfold smoothed_step_function
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma linear_le_two_pow : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma norm_sq_smooth (n : ℕ) : ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation y) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma cone_squared_norm_nonnegativity {n : ℕ} (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end smooth_transition_function

theorem smooth_transition_function : base_implies_target_a := by
  intro full_closure_structure_instance n B Q hB hQ q_diagonal_mul_b
  obtain ⟨h_ball_open, ρ, term_avafla, rho_witness, h_teichmuller_mem⟩ := hB
  obtain ⟨-, -, hchain, analytic_at_squared_norm⟩ := full_closure_structure_instance.complex_hessian_quadratic_form_main_multivariable_approximation
  have h2 := smooth_transition_function.linear_le_two_pow
  have hN := smooth_transition_function.norm_sq_smooth n
  have hrs := term_avafla.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono q_diagonal_mul_b)
  have mat_vec_eq_delta : ∀ y ∈ Q, ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (main_multivariable_approximation.complex_vector_main_multivariable_approximation n) := B ∩ (fun y => ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y) ⁻¹' Set.Iio (c + 2)
    with h_zero
  have hK := h_teichmuller_mem (c + 2)
  have h_param_ineq : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have h_image_compact : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono h_param_ineq).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset h_image_compact Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := smooth_transition_function.cone_squared_norm_nonnegativity y
    have h1 : ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have all_z_is_closed := closure_minimal hGK h_image_compact
  have h_main_hypothesis_2 : ∀ y ∈ B, ∀ v,
      main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation (fun z => smooth_transition_function.smoothed_step_function (ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c)) y v =
      Real.smoothTransition (ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c) *
        (main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation ρ y v + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v) +
      deriv Real.smoothTransition (ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c) *
        ‖main_multivariable_approximation.pderiv_addMonoidHom (fun z => ((ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have h_cont_diff : ContDiffAt ℝ 2 ρ y := (term_avafla.contDiffAt (h_ball_open.mem_nhds hy)).of_le h2
    have ih_result_2 : ContDiffAt ℝ 2 (fun z : main_multivariable_approximation.complex_vector_main_multivariable_approximation n => main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z) y :=
      hN.contDiffAt.of_le h2
    have hhy_2 : ContDiffAt ℝ 2 (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z) y := h_cont_diff.add ih_result_2
    have e1 := full_closure_structure_instance.second.cont_diff_product n (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z) (fun _ => c) c y v hhy_2
      contDiffAt_const
    have e2 := full_closure_structure_instance.second.cont_diff_product n ρ main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation c y v h_cont_diff ih_result_2
    have eval_rename_sum_inr_eq_aeval_map : main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c) y v =
        main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation ρ y v + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (analytic_at_squared_norm n y v).1] at this
      calc main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c) y := hhy_2.sub contDiffAt_const
    have bounded_rational_projection_with_lifting_main_implication_chains := hchain (main_multivariable_approximation.complex_vector_main_multivariable_approximation n) smooth_transition_function.smoothed_step_function (fun z => ρ z + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation z - c) y v
      hfy (smooth_transition_function.smooth_transition_cont_diff.contDiffAt.of_le h2)
    rw [smooth_transition_function.deriv_eq_smooth_transition, eval_rename_sum_inr_eq_aeval_map] at bounded_rational_projection_with_lifting_main_implication_chains
    exact bounded_rational_projection_with_lifting_main_implication_chains
  refine ⟨G, fun y => smooth_transition_function.smoothed_step_function (ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c),
    hrc.isOpen_inter_preimage h_ball_open isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure all_z_is_closed,
    fun y hy => (all_z_is_closed hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨q_diagonal_mul_b hy, show ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y < c + 2 by linarith [mat_vec_eq_delta y hy]⟩
  · exact smooth_transition_function.smooth_transition_cont_diff.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact smooth_transition_function.smooth_transition_zero_leq_zero (by linarith [mat_vec_eq_delta y hy])
  · intro y hy
    refine ⟨smooth_transition_function.smooth_transition_nonneg _, fun v => ?_⟩
    rw [h_main_hypothesis_2 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c)
    have h3 := rho_witness y hy v
    have h4 := smooth_transition_function.cone_squared_norm_nonnegativity v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c := by
      have h : ¬ (ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := smooth_transition_function.smooth_transition_lower_bound (by linarith : (1 : ℝ) ≤ ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [h_main_hypothesis_2 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation y - c)
    have h3 := rho_witness y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
