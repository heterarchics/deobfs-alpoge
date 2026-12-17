import Proofs.weighted_integral_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.smooth_cutoff_construction

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.weighted_integral_bounds
  bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.quadratic_defect_estimates

variable {n : ℕ}

def smooth_transition_composite (y : complex_vector_main_multivariable_approximation n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - squared_norm_sum_main_multivariable_approximation y))

theorem smooth_transition_contdiff : ContDiff ℝ ∞ (smooth_transition_composite : complex_vector_main_multivariable_approximation n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub smooth_2))

theorem smooth_transition_eq_one_small {y : complex_vector_main_multivariable_approximation n} (hy : squared_norm_sum_main_multivariable_approximation y < 1 / 16) : smooth_transition_composite y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smooth_transition_vanishes_above_quarter {y : complex_vector_main_multivariable_approximation n} (hy : 1 / 4 ≤ squared_norm_sum_main_multivariable_approximation y) : smooth_transition_composite y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem smooth_transition_range (y : complex_vector_main_multivariable_approximation n) : 0 ≤ smooth_transition_composite y ∧ smooth_transition_composite y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem fderiv_vanishes_near_boundary {y : complex_vector_main_multivariable_approximation n} (hy : squared_norm_sum_main_multivariable_approximation y < 1 / 16) : fderiv ℝ smooth_transition_composite y = 0 := by
  have h : (smooth_transition_composite : complex_vector_main_multivariable_approximation n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : complex_vector_main_multivariable_approximation n | squared_norm_sum_main_multivariable_approximation z < 1 / 16} :=
      isOpen_lt (smooth_2 (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using smooth_transition_eq_one_small hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem fderiv_cutoff_bounded : ∃ K, 0 ≤ K ∧ ∀ y : complex_vector_main_multivariable_approximation n, ‖fderiv ℝ smooth_transition_composite y‖ ≤ K := by
  have hsupp : HasCompactSupport (smooth_transition_composite : complex_vector_main_multivariable_approximation n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : complex_vector_main_multivariable_approximation n) 1) fun y hy => smooth_transition_vanishes_above_quarter ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [entry_bounded_by_norm y]
  obtain ⟨K, hK⟩ := (smooth_transition_contdiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def gaussian_weighted_cutoff (P : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : ℂ := (smooth_transition_composite y : ℂ) * cexp (1 / 2 * P y)

theorem gaussian_weighted_cutoff_vanishes (P : complex_vector_main_multivariable_approximation n → ℂ) {y : complex_vector_main_multivariable_approximation n} (hy : 1 / 4 < squared_norm_sum_main_multivariable_approximation y) :
    gaussian_weighted_cutoff P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : complex_vector_main_multivariable_approximation n | 1 / 4 < squared_norm_sum_main_multivariable_approximation z} := isOpen_lt continuous_const (smooth_2 (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [gaussian_weighted_cutoff, smooth_transition_vanishes_above_quarter hz.le]

theorem norm_lt_one_implies_ball {y : complex_vector_main_multivariable_approximation n} (hy : squared_norm_sum_main_multivariable_approximation y < 1) : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [entry_bounded_by_norm y, norm_nonneg y]

theorem gaussian_weighted_cutoff_smooth {P : complex_vector_main_multivariable_approximation n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (gaussian_weighted_cutoff P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : squared_norm_sum_main_multivariable_approximation y < 1
  · have h_deriv_approx : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (norm_lt_one_implies_ball hy))
    exact (ofRealCLM.contDiff.comp smooth_transition_contdiff).contDiffAt.mul
      ((contDiffAt_const.mul h_deriv_approx).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (gaussian_weighted_cutoff_vanishes P (by linarith))

theorem standard_basis_unit_norm (j : Fin n) : ‖standard_basis_vector_main_multivariable_approximation j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [standard_basis_vector_main_multivariable_approximation]
  · simp [standard_basis_vector_main_multivariable_approximation, h]

theorem exp_half_norm_squared (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem fderiv_gaussian_weighted_cutoff_bound {P : complex_vector_main_multivariable_approximation n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : complex_vector_main_multivariable_approximation n}
    (hy : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1) (u : complex_vector_main_multivariable_approximation n) :
    ‖complex_holomorphic_derivative (gaussian_weighted_cutoff P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖complex_holomorphic_derivative P y u‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖ * ‖u‖) := by
  have h_divides : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (smooth_transition_composite z : ℂ)) (ofRealCLM.comp (fderiv ℝ smooth_transition_composite y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((smooth_transition_contdiff.differentiable (by simp)) y).hasFDerivAt
  have hE := (h_divides.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (smooth_transition_composite z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ smooth_transition_composite y
  have key : complex_holomorphic_derivative (gaussian_weighted_cutoff P) y u = cexp (1 / 2 * P y) * ((smooth_transition_composite y : ℂ) / 2 * complex_holomorphic_derivative P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold complex_holomorphic_derivative
    rw [show gaussian_weighted_cutoff P = fun z => (smooth_transition_composite z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(smooth_transition_composite y : ℂ) / 2 * complex_holomorphic_derivative P y u‖ ≤ ‖complex_holomorphic_derivative P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smooth_transition_range y).1]
    have := (smooth_transition_range y).2
    have := norm_nonneg (complex_holomorphic_derivative P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem gaussian_weighted_cutoff_main_estimate {P : complex_vector_main_multivariable_approximation n → ℂ} {v : complex_vector_main_multivariable_approximation n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (smooth_transition_composite : complex_vector_main_multivariable_approximation n → ℝ) y‖ ≤ K)
    (h_matrix_identity : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖complex_holomorphic_derivative P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖complex_holomorphic_derivative (gaussian_weighted_cutoff P) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (-v y) ≤ truncated_weight_function_weighted_integral_bounds (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖gaussian_weighted_cutoff P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ squared_norm_sum_main_multivariable_approximation y → gaussian_weighted_cutoff P y = 0) ∧
    ‖gaussian_weighted_cutoff P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [exp_half_norm_squared, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h_matrix_identity y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [gaussian_weighted_cutoff, smooth_transition_vanishes_above_quarter hy], ?_⟩
  · by_cases h1 : squared_norm_sum_main_multivariable_approximation y < 1
    · have hy := norm_lt_one_implies_ball h1
      have hd := fderiv_gaussian_weighted_cutoff_bound hP hy (standard_basis_vector_main_multivariable_approximation j)
      have hdP := (h_matrix_identity y hy).2 (standard_basis_vector_main_multivariable_approximation j)
      have hax := standard_basis_unit_norm j
      have hny := norm_nonneg y
      have h_deriv_bound_5 : ‖complex_holomorphic_derivative P y (standard_basis_vector_main_multivariable_approximation j)‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖ * ‖standard_basis_vector_main_multivariable_approximation j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖ := by
        have := norm_nonneg (fderiv ℝ (smooth_transition_composite : complex_vector_main_multivariable_approximation n → ℝ) y)
        have : c * ‖y‖ * ‖standard_basis_vector_main_multivariable_approximation j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (standard_basis_vector_main_multivariable_approximation j)]
      have hsq : ‖complex_holomorphic_derivative (gaussian_weighted_cutoff P) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left h_deriv_bound_5 (norm_nonneg _))) 2
      have exp_nilpotent_intertiner : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have log_bound : ‖complex_holomorphic_derivative (gaussian_weighted_cutoff P) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖) ^ 2 := by
        calc ‖complex_holomorphic_derivative (gaussian_weighted_cutoff P) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans exp_nilpotent_intertiner) (sq_nonneg _)
      by_cases h2 : squared_norm_sum_main_multivariable_approximation y < 1 / 16
      · simp only [truncated_weight_function_weighted_integral_bounds, h2, ↓reduceIte]
        rw [fderiv_vanishes_near_boundary h2, norm_zero, add_zero] at log_bound
        refine log_bound.trans ?_
        have hn := entry_bounded_by_norm y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * squared_norm_sum_main_multivariable_approximation y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * squared_norm_sum_main_multivariable_approximation y := by ring
      · simp only [truncated_weight_function_weighted_integral_bounds, h2, h1, ↓reduceIte]
        refine log_bound.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ smooth_transition_composite y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ squared_norm_sum_main_multivariable_approximation y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (gaussian_weighted_cutoff P) y = 0 := by
        rw [(gaussian_weighted_cutoff_vanishes P (by linarith : (1 : ℝ) / 4 < squared_norm_sum_main_multivariable_approximation y)).fderiv_eq, fderiv_const_apply]
      simp only [truncated_weight_function_weighted_integral_bounds, h1, h2, ↓reduceIte, complex_holomorphic_derivative, hz]
      simp
  · by_cases h1 : squared_norm_sum_main_multivariable_approximation y < 1
    · have hy := norm_lt_one_implies_ball h1
      have : ‖gaussian_weighted_cutoff P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [gaussian_weighted_cutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smooth_transition_range y).1]
        have := (smooth_transition_range y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖gaussian_weighted_cutoff P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show gaussian_weighted_cutoff P y = 0 by simp [gaussian_weighted_cutoff, smooth_transition_vanishes_above_quarter (by linarith : (1 : ℝ) / 4 ≤ squared_norm_sum_main_multivariable_approximation y)]]
      simp [Real.exp_nonneg]
  · have h0 : squared_norm_sum_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation n) = 0 := by simp [squared_norm_sum_main_multivariable_approximation]
    have hc0 := smooth_transition_eq_one_small (n := n) (y :=           0) (by rw [h0]; norm_num)
    have hasFDeriv_re_of_hasDerivAt : (P 0).re = v 0 := by
      have := (h_matrix_identity 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [gaussian_weighted_cutoff, hc0, Complex.ofReal_one, one_mul, exp_half_norm_squared, hasFDeriv_re_of_hasDerivAt, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.smooth_cutoff_construction
