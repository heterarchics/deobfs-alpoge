import Mathlib
import Proofs.iterated_divided_slope

noncomputable section

open Metric Complex Set Filter Topology Real

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule.cauchy_coefficients_taylor

open bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule.iterated_divided_slopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def cauchy_coefficient_formula (F : ℂ → ℂ → E) (r : ℝ) (k : ℕ) (w : ℂ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • F s w

omit [CompleteSpace E] in
private theorem has_deriv_at_from_fderiv_cauchy_coefficients_taylor {F : ℂ → ℂ → E} {s w : ℂ}
    (h : DifferentiableAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w)) :
    HasDerivAt (F s) (fderiv ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w) ((0 : ℂ), (1 : ℂ))) w := by
  have h2 : HasDerivAt (fun w' : ℂ => (s, w')) ((0 : ℂ), (1 : ℂ)) w :=
    (hasDerivAt_const w s).prodMk (hasDerivAt_id w)
  exact h.hasFDerivAt.comp_hasDerivAt w h2

omit [CompleteSpace E] in
private theorem analytic_at_partial_slice {F : ℂ → ℂ → E} {s w : ℂ}
    (h : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w)) : AnalyticAt ℂ (fun s' => F s' w) s := by
  have := AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun s' : ℂ => (s', w)) h
    (analyticAt_id.prod analyticAt_const)
  exact this

omit [CompleteSpace E] in
private theorem norm_smul_inv_bound (t : ℂ) (x : E) : ‖(t ^ 3)⁻¹ • (t ^ 3 • x)‖ ≤ ‖x‖ := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [inv_smul_smul₀ (pow_ne_zero 3 ht)]

theorem taylor_remainder_estimate {F : ℂ → ℂ → E} {r M : ℝ} (hr : 0 < r)
    (hF : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, z))
    (hM : ∀ s ∈ closedBall (0 : ℂ) r, ∀ z ∈ closedBall (0 : ℂ) 1, ‖F s z‖ ≤ M) :
    ∃ (W : ℂ → E) (R : ℂ → ℂ → E),
      AnalyticOnNhd ℂ W (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖W z‖ ≤ 4 * M / r ^ 2) ∧
      ∀ t ∈ ball (0 : ℂ) r, AnalyticOnNhd ℂ (R t) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖R t z‖ ≤ 8 * M / r ^ 3 ∧
          F t z = F 0 z + t • deriv (fun s => F s z) 0 + t ^ 2 • W z + t ^ 3 • R t z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℝ, (∀ s ∈ closedBall (0 : ℂ) r, ‖deriv (F s) z‖ ≤ b) →
          ‖deriv W z‖ ≤ 4 * b / r ^ 2 ∧ ‖deriv (R t) z‖ ≤ 8 * b / r ^ 3 := by
  set F' : ℂ × ℂ → E := fun p => F p.1 p.2 with hF'
  have norm_inv_two_real_le_one : r < 2 * r := by linarith
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) (2 * r)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_thickening_subset_open (isOpen_analyticAt ℂ F')
    (fun p hp => by have := hF p.1 hp.1 p.2 hp.2; rwa [Prod.mk.eta] at this)
  have box_extension_bound : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z₀ ∈ closedBall (0 : ℂ) 1, ∀ w, dist w z₀ < δ →
      AnalyticAt ℂ F' (s, w) := by
    intro s hs z₀ hz₀ w hw
    apply hsub
    rw [Metric.mem_thickening_iff]
    exact ⟨(s, z₀), ⟨hs, hz₀⟩, by simpa [Prod.dist_eq, hδ] using hw⟩
  set O : Set ℂ := ⋃ z₀ ∈ closedBall (0 : ℂ) 1, ball z₀ (δ / 2) with hO
  have is_open_union : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have h_k_prop : closedBall (0 : ℂ) 1 ⊆ O := fun z hz => mem_biUnion hz (mem_ball_self (by positivity))
  have analytic_on_ball_3 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ O, AnalyticAt ℂ F' (s, w) := by
    intro s hs w hw
    obtain ⟨z₀, hz₀, hw⟩ := mem_iUnion₂.1 hw
    exact box_extension_bound s hs z₀ hz₀ w (by have := mem_ball.1 hw; linarith)
  have h_sphere_subset : ∀ s ∈ sphere (0 : ℂ) r, s ∈ closedBall (0 : ℂ) (2 * r) := fun s hs => by
    rw [mem_sphere_zero_iff_norm] at hs; rw [mem_closedBall_zero_iff]; linarith
  have kernel_nonzero : ∀ s ∈ sphere (0 : ℂ) r, s ≠ 0 := fun s hs => Metric.ne_of_mem_sphere hs hr.ne'
  have hderiv : ∀ k : ℕ, ∀ w₀ ∈ O, HasDerivAt (cauchy_coefficient_formula F r k)
      ((2 * π * I : ℂ)⁻¹ • ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) w₀) w₀ := by
    intro k w₀ hw₀
    obtain ⟨z₀, hz₀, h_im_lt_half_eps⟩ := mem_iUnion₂.1 hw₀
    have h_analytic_eval_2 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ closedBall w₀ (δ / 4), AnalyticAt ℂ F' (s, w) := by
      intro s hs w hw
      refine box_extension_bound s hs z₀ hz₀ w ?_
      have h1 := mem_closedBall.1 hw
      have h2 := mem_ball.1 h_im_lt_half_eps
      calc dist w z₀ ≤ dist w w₀ + dist w₀ z₀ := dist_triangle _ _ _
        _ < δ := by linarith
    have hcont : ContinuousOn (fun p : ℂ × ℂ => (p.1 ^ (k + 1))⁻¹ • fderiv ℂ F' p ((0 : ℂ), (1 : ℂ)))
        (sphere (0 : ℂ) r ×ˢ closedBall w₀ (δ / 4)) := by
      intro p hp
      apply ContinuousAt.continuousWithinAt
      have hp' : AnalyticAt ℂ F' p := by
        have := h_analytic_eval_2 p.1 (h_sphere_subset _ hp.1) p.2 hp.2; rwa [Prod.mk.eta] at this
      refine ContinuousAt.smul ?_ ?_
      · exact (continuousAt_fst.pow _).inv₀ (pow_ne_zero _ (kernel_nonzero _ hp.1))
      · exact hp'.fderiv.continuousAt.clm_apply continuousAt_const
    obtain ⟨b, hb⟩ := ((isCompact_sphere (0 : ℂ) r).prod
      (isCompact_closedBall w₀ (δ / 4))).exists_bound_of_continuousOn hcont
    have h_diff_on : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ closedBall w₀ (δ / 4),
        HasDerivAt (F s) (fderiv ℂ F' (s, w) ((0 : ℂ), (1 : ℂ))) w :=
      fun s hs w hw => has_deriv_at_from_fderiv_cauchy_coefficients_taylor (h_analytic_eval_2 s hs w hw).differentiableAt
    have key := differentiate_contour_integral (G := fun s w => (s ^ (k + 1))⁻¹ • F s w)
      (G' := fun s w => (s ^ (k + 1))⁻¹ • fderiv ℂ F' (s, w) ((0 : ℂ), (1 : ℂ))) (r := r) (ε := δ / 4)
      (b := b) (w₀ := w₀) hr.le (by positivity)
      (fun s hs w hw => (h_diff_on s (h_sphere_subset s hs) w (ball_subset_closedBall hw)).const_smul _)
      (fun s hs w hw => hb (s, w) ⟨hs, ball_subset_closedBall hw⟩)
      (fun w hw s hs => by
        apply ContinuousAt.continuousWithinAt
        refine ContinuousAt.smul ?_ ?_
        · exact (continuousAt_id.pow _).inv₀ (pow_ne_zero _ (kernel_nonzero _ hs))
        · exact (analytic_at_partial_slice (h_analytic_eval_2 s (h_sphere_subset s hs) w (ball_subset_closedBall hw))).continuousAt)
      (fun s hs => by
        apply ContinuousAt.continuousWithinAt
        have hp' := h_analytic_eval_2 s (h_sphere_subset s hs) w₀ (mem_closedBall_self (by positivity))
        refine ContinuousAt.smul ?_ ?_
        · exact (continuousAt_id.pow _).inv₀ (pow_ne_zero _ (kernel_nonzero _ hs))
        · have hc : ContinuousAt (fun s' : ℂ => (s', w₀)) s :=
            continuousAt_id.prodMk continuousAt_const
          exact (ContinuousAt.comp (g := fderiv ℂ F') (f := fun s' : ℂ => (s', w₀)) (hp'.fderiv.continuousAt) hc).clm_apply
            continuousAt_const)
    have graded_eigenvector_fixed := key.const_smul ((2 * π * I : ℂ)⁻¹)
    have jacobian_eq_2 : (∮ s in C(0, r), (s ^ (k + 1))⁻¹ • fderiv ℂ F' (s, w₀) ((0 : ℂ), (1 : ℂ))) =
        ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) w₀ := by
      refine circleIntegral.integral_congr hr.le fun s hs => ?_
      rw [(h_diff_on s (h_sphere_subset s hs) w₀ (mem_closedBall_self (by positivity))).deriv]
    rw [jacobian_eq_2] at graded_eigenvector_fixed
    exact graded_eigenvector_fixed
  have h_analytic_on_2 : ∀ k, AnalyticOnNhd ℂ (cauchy_coefficient_formula F r k) O := fun k =>
    DifferentiableOn.analyticOnNhd (fun w hw => (hderiv k w hw).differentiableAt.differentiableWithinAt) is_open_union
  have diff_on_ball_2 : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableOn ℂ (fun s => F s z) (ball 0 (2 * r)) :=
    fun z hz s hs => (analytic_at_partial_slice (hF s (ball_subset_closedBall hs) z hz)).differentiableAt.differentiableWithinAt
  have hrep : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1,
      cauchy_coefficient_formula F r k z = iterated_divided_slope k (fun s => F s z) 0 := fun k z hz =>
    iterated_divided_slope_cauchy_integral hr norm_inv_two_real_le_one (diff_on_ball_2 z hz) k
  have deriv_diff_on : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun s => deriv (F s) z) (ball 0 (2 * r)) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h1 : DifferentiableOn ℂ (fun s => fderiv ℂ F' (s, z) ((0 : ℂ), (1 : ℂ))) (ball 0 (2 * r)) := by
      intro s hs
      have hp := hF s (ball_subset_closedBall hs) z hz'
      have hc : DifferentiableAt ℂ (fun s' : ℂ => (s', z)) s :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact ((DifferentiableAt.comp (g := fderiv ℂ F') s hp.fderiv.differentiableAt hc).clm_apply
        (differentiableAt_const _)).differentiableWithinAt
    refine h1.congr fun s hs => ?_
    exact (has_deriv_at_from_fderiv_cauchy_coefficients_taylor (hF s (ball_subset_closedBall hs) z hz').differentiableAt).deriv
  have h_ball_prop_2 : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
      (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) z) =
        iterated_divided_slope k (fun s => deriv (F s) z) 0 := fun k z hz =>
    iterated_divided_slope_cauchy_integral hr norm_inv_two_real_le_one (deriv_diff_on z hz) k
  have house_one_le_one_house_function_and_theta_polynomials : ∀ g : ℂ → E, iterated_divided_slope 1 g 0 = deriv g 0 := fun g => by
    show dslope g 0 0 = _
    exact dslope_same _ _
  refine ⟨cauchy_coefficient_formula F r 2, fun t w => (t ^ 3)⁻¹ • (F t w - cauchy_coefficient_formula F r 0 w - t • cauchy_coefficient_formula F r 1 w -
    t ^ 2 • cauchy_coefficient_formula F r 2 w), (h_analytic_on_2 2).mono h_k_prop, ?_, ?_⟩
  · intro z hz
    rw [hrep 2 z hz]
    calc _ ≤ 2 ^ 2 * M / r ^ 2 := iterated_divided_slope_bound hr norm_inv_two_real_le_one (diff_on_ball_2 z hz) (fun s hs => hM s hs z hz) 2 0
            (mem_closedBall_self hr.le)
      _ = 4 * M / r ^ 2 := by norm_num
  intro t ht
  have htc : t ∈ closedBall (0 : ℂ) (2 * r) := by
    rw [mem_ball_zero_iff] at ht; rw [mem_closedBall_zero_iff]; linarith
  have has_deriv_at_2 : ∀ w ∈ O, HasDerivAt (fun w => (t ^ 3)⁻¹ • (F t w - cauchy_coefficient_formula F r 0 w -
      t • cauchy_coefficient_formula F r 1 w - t ^ 2 • cauchy_coefficient_formula F r 2 w))
      ((t ^ 3)⁻¹ • (deriv (F t) w - (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (0 + 1))⁻¹ • deriv (F s) w) -
        t • (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (1 + 1))⁻¹ • deriv (F s) w) -
        t ^ 2 • (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (2 + 1))⁻¹ • deriv (F s) w))) w := by
    intro w hw
    have chi_in_weighted_set : HasDerivAt (F t) (deriv (F t) w) w :=
      (has_deriv_at_from_fderiv_cauchy_coefficients_taylor (analytic_on_ball_3 t htc w hw).differentiableAt).differentiableAt.hasDerivAt
    exact (((chi_in_weighted_set.sub (hderiv 0 w hw)).sub ((hderiv 1 w hw).const_smul t)).sub
      ((hderiv 2 w hw).const_smul (t ^ 2))).const_smul ((t ^ 3)⁻¹)
  refine ⟨(DifferentiableOn.analyticOnNhd (fun w hw => (has_deriv_at_2 w hw).differentiableAt.differentiableWithinAt)
    is_open_union).mono h_k_prop, ?_, ?_⟩
  · intro z hz
    have exp_nilpotent_intertiner := taylor_expansion_divided_slopes (fun s => F s z) t
    have hdiff : F t z - cauchy_coefficient_formula F r 0 z - t • cauchy_coefficient_formula F r 1 z - t ^ 2 • cauchy_coefficient_formula F r 2 z =
        t ^ 3 • iterated_divided_slope 3 (fun s => F s z) t := by
      rw [hrep 0 z hz, hrep 1 z hz, hrep 2 z hz, exp_nilpotent_intertiner]
      have h0 : iterated_divided_slope 0 (fun s => F s z) 0 = F 0 z := rfl
      rw [h0]
      abel
    simp only
    rw [hdiff]
    refine ⟨(norm_smul_inv_bound t _).trans ?_, ?_⟩
    · calc _ ≤ 2 ^ 3 * M / r ^ 3 := iterated_divided_slope_bound hr norm_inv_two_real_le_one (diff_on_ball_2 z hz) (fun s hs => hM s hs z hz) 3 t
            (ball_subset_closedBall ht)
        _ = 8 * M / r ^ 3 := by norm_num
    · by_cases h0 : t = 0
      · subst h0; simp
      · rw [smul_inv_smul₀ (pow_ne_zero 3 h0), hrep 2 z hz, ← house_one_le_one_house_function_and_theta_polynomials]
        exact exp_nilpotent_intertiner
  · intro z hz b hb
    have h_xj_in_o := h_k_prop (ball_subset_closedBall hz)
    have b_is_homogeneous := fun k => iterated_divided_slope_bound hr norm_inv_two_real_le_one (deriv_diff_on z hz) hb k
    constructor
    · rw [(hderiv 2 z h_xj_in_o).deriv, h_ball_prop_2 2 z hz]
      calc _ ≤ 2 ^ 2 * b / r ^ 2 := b_is_homogeneous 2 0 (mem_closedBall_self hr.le)
        _ = 4 * b / r ^ 2 := by norm_num
    · rw [(has_deriv_at_2 z h_xj_in_o).deriv, h_ball_prop_2 0 z hz, h_ball_prop_2 1 z hz, h_ball_prop_2 2 z hz]
      have exp_nilpotent_intertiner := taylor_expansion_divided_slopes (fun s => deriv (F s) z) t
      have hdiff : deriv (F t) z - iterated_divided_slope 0 (fun s => deriv (F s) z) 0 -
          t • iterated_divided_slope 1 (fun s => deriv (F s) z) 0 - t ^ 2 • iterated_divided_slope 2 (fun s => deriv (F s) z) 0 =
          t ^ 3 • iterated_divided_slope 3 (fun s => deriv (F s) z) t := by
        rw [exp_nilpotent_intertiner]
        have h0 : iterated_divided_slope 0 (fun s => deriv (F s) z) 0 = deriv (F 0) z := rfl
        rw [h0]
        abel
      rw [hdiff]
      refine (norm_smul_inv_bound t _).trans ?_
      calc _ ≤ 2 ^ 3 * b / r ^ 3 := b_is_homogeneous 3 t (ball_subset_closedBall ht)
        _ = 8 * b / r ^ 3 := by norm_num

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule.cauchy_coefficients_taylor
