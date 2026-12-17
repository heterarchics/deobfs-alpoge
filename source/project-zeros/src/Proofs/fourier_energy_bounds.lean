module

public import Proofs.prime_sum_integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace fourier_energy_bounds

noncomputable def summed_squared_fourier (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖complex_exponential_integral T (F τ) t‖ ^ 2

theorem summed_squared_nonneg (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ summed_squared_fourier T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fourier_integrability {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem fourier_modulus (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem fourier_additive {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    complex_exponential_integral T (F + H) t = complex_exponential_integral T F t + complex_exponential_integral T H t := by
  unfold complex_exponential_integral
  rw [← intervalIntegral.integral_add (fourier_integrability hF t)
    (fourier_integrability hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem fourier_continuous {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (complex_exponential_integral T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (fourier_integrability hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (fourier_modulus F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem continuous_energy_function_fourier_energy_bounds {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (summed_squared_fourier T F) := by
  show Continuous fun t => ∑ τ : G, ‖complex_exponential_integral T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((fourier_continuous (hF τ)).norm.pow 2)

theorem energy_sum_bound {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : summed_squared_fourier T (P + Q) t ≤ 2 * summed_squared_fourier T P t + 2 * summed_squared_fourier T Q t := by
  unfold summed_squared_fourier
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : complex_exponential_integral T ((P + Q) τ) t = complex_exponential_integral T (P τ) t + complex_exponential_integral T (Q τ) t :=
    fourier_additive (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (complex_exponential_integral T (P τ) t) (complex_exponential_integral T (Q τ) t)
  have h2 := norm_nonneg (complex_exponential_integral T (P τ) t + complex_exponential_integral T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖complex_exponential_integral T (P τ) t‖ - ‖complex_exponential_integral T (Q τ) t‖)]

theorem convolution_norm_inequality_fourier_energy_bounds (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem wavelet_measurable (D : analytic_input_data sh) (k : D.idx) (δ : ℝ) : Measurable (D.action_2 k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.entire_function_subalgebra k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem operator_continuity (D : analytic_input_data sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.dirichlet_cross_term T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, complex_exponential_integral T (F (σ * τ)) t * starRingEnd ℂ (complex_exponential_integral T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (fourier_continuous (hF _)).mul (Complex.continuous_conj.comp (fourier_continuous (hH τ))))

theorem bilinear_coefficient_norm_bound (D : analytic_input_data sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.dirichlet_cross_term T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T H t)) :=
  convolution_norm_inequality_fourier_energy_bounds (fun σ => D.coef σ k) (fun τ => complex_exponential_integral T (F τ) t)
    (fun τ => complex_exponential_integral T (H τ) t)

theorem bilinear_polarization_identity (D : analytic_input_data sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.dirichlet_cross_term T k (F + P) (F + P) t - D.dirichlet_cross_term T k F F t =
      D.dirichlet_cross_term T k F P t + D.dirichlet_cross_term T k P F t + D.dirichlet_cross_term T k P P t := by
  have e : ∀ τ, complex_exponential_integral T ((F + P) τ) t = complex_exponential_integral T (F τ) t + complex_exponential_integral T (P τ) t :=
    fun τ => fourier_additive (hF τ) (hP τ) t
  simp only [analytic_input_data.dirichlet_cross_term, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurable_wavelet_energy_product (D : analytic_input_data sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.action_2 k δ t| * summed_squared_fourier T F t :=
  (continuous_abs.measurable.comp (wavelet_measurable D k δ)).mul (continuous_energy_function_fourier_energy_bounds hF).measurable

theorem lintegral_wavelet_energy_finite (D : analytic_input_data sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.enreal_integral_bound T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrable_wavelet_energy_product (D : analytic_input_data sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.enreal_integral_bound T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.action_2 k δ t| * summed_squared_fourier T F t :=
  ⟨(measurable_wavelet_energy_product D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _))).2
      (lt_top_iff_ne_top.2 (lintegral_wavelet_energy_finite D h k))⟩

theorem energy_decomposition_sum (D : analytic_input_data sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.enreal_integral_bound T δ F ≠ ⊤) :
    (D.enreal_integral_bound T δ F).toReal = ∑ k, ∫ t, |D.action_2 k δ t| * summed_squared_fourier T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => lintegral_wavelet_energy_finite D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _))
    (measurable_wavelet_energy_product D k δ hF).aestronglyMeasurable).symm

theorem integrable_wavelet_quadratic_real_part (D : analytic_input_data sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.enreal_integral_bound T δ F ≠ ⊤) :
    Integrable fun t => D.action_2 k δ t * (D.dirichlet_cross_term T k F F t).re := by
  refine Integrable.mono' ((integrable_wavelet_energy_product D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((wavelet_measurable D k δ).mul
      (Complex.measurable_re.comp (operator_continuity D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := bilinear_coefficient_norm_bound D T k F F t
    rw [Real.mul_self_sqrt (summed_squared_nonneg _ _ _)] at h1
    calc |D.action_2 k δ t| * |(D.dirichlet_cross_term T k F F t).re|
        ≤ |D.action_2 k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * summed_squared_fourier T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.action_2 k δ t| * summed_squared_fourier T F t) := by ring

theorem integrable_wavelet_energy_geometric_mean (D : analytic_input_data sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_witness_36 : D.enreal_integral_bound T δ F ≠ ⊤) (h_bound_42 : D.enreal_integral_bound T δ P ≠ ⊤) :
    Integrable fun t => |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t)) := by
  refine Integrable.mono' ((integrable_wavelet_energy_product D hF h_witness_36 k).add (integrable_wavelet_energy_product D hP h_bound_42 k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (wavelet_measurable D k δ)).mul
      ((continuous_energy_function_fourier_energy_bounds hF).sqrt.mul (continuous_energy_function_fourier_energy_bounds hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))‖ ≤
      |D.action_2 k δ t| * summed_squared_fourier T F t + |D.action_2 k δ t| * summed_squared_fourier T P t
    have a := Real.sqrt_nonneg (summed_squared_fourier T F t)
    have b := Real.sqrt_nonneg (summed_squared_fourier T P t)
    have ha := Real.mul_self_sqrt (summed_squared_nonneg T F t)
    have hb := Real.mul_self_sqrt (summed_squared_nonneg T P t)
    have hw := abs_nonneg (D.action_2 k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(summed_squared_fourier T F t) * √(summed_squared_fourier T P t) ≤ summed_squared_fourier T F t + summed_squared_fourier T P t := by
      nlinarith [sq_nonneg (√(summed_squared_fourier T F t) - √(summed_squared_fourier T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem quadratic_difference_bound (D : analytic_input_data sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.action_2 k δ t * (D.dirichlet_cross_term T k (F + P) (F + P) t).re -
        D.action_2 k δ t * (D.dirichlet_cross_term T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))) +
        |D.action_2 k δ t| * summed_squared_fourier T P t) := by
  rw [← mul_sub, ← Complex.sub_re, bilinear_polarization_identity D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := bilinear_coefficient_norm_bound D T k F P t
  have h2 := bilinear_coefficient_norm_bound D T k P F t
  have h3 := bilinear_coefficient_norm_bound D T k P P t
  have h_closed_ball_prop : √(summed_squared_fourier T P t) * √(summed_squared_fourier T P t) = summed_squared_fourier T P t :=
    Real.mul_self_sqrt (summed_squared_nonneg _ _ _)
  have hasFDeriv_re_of_hasDerivAt : |(D.dirichlet_cross_term T k F P t + D.dirichlet_cross_term T k P F t + D.dirichlet_cross_term T k P P t).re| ≤
      ‖D.dirichlet_cross_term T k F P t‖ + ‖D.dirichlet_cross_term T k P F t‖ + ‖D.dirichlet_cross_term T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.action_2 k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(summed_squared_fourier T P t) * √(summed_squared_fourier T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(summed_squared_fourier T P t) * √(summed_squared_fourier T P t))) :=
        mul_le_mul_of_nonneg_left (hasFDeriv_re_of_hasDerivAt.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [h_closed_ball_prop]; ring

theorem cauchy_schwarz_integral_inequality (D : analytic_input_data sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_witness_36 : D.enreal_integral_bound T δ F ≠ ⊤) (h_bound_42 : D.enreal_integral_bound T δ P ≠ ⊤) :
    ∫ t, |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t)) ≤
      √(∫ t, |D.action_2 k δ t| * summed_squared_fourier T F t) * √(∫ t, |D.action_2 k δ t| * summed_squared_fourier T P t) := by
  have h_finite_place_log : ∀ t, 0 ≤ |D.action_2 k δ t| * summed_squared_fourier T F t :=
    fun t => mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _)
  have prime_count_in_interval : ∀ t, 0 ≤ |D.action_2 k δ t| * summed_squared_fourier T P t :=
    fun t => mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _)
  have hfg : ∀ t, |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t)) =
      √(|D.action_2 k δ t| * summed_squared_fourier T F t) * √(|D.action_2 k δ t| * summed_squared_fourier T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))
        = (√|D.action_2 k δ t| * √|D.action_2 k δ t|) * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.action_2 k δ t| * summed_squared_fourier T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_wavelet_energy_product D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrable_wavelet_energy_product D hF h_witness_36 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (h_finite_place_log t)).symm)
  have action_end : MemLp (fun t => √(|D.action_2 k δ t| * summed_squared_fourier T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_wavelet_energy_product D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrable_wavelet_energy_product D hP h_bound_42 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (prime_count_in_interval t)).symm)
  have e1 : ∫ t, √(|D.action_2 k δ t| * summed_squared_fourier T F t) ^ (2 : ℝ) =
      ∫ t, |D.action_2 k δ t| * summed_squared_fourier T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (h_finite_place_log t)])
  have e2 : ∫ t, √(|D.action_2 k δ t| * summed_squared_fourier T P t) ^ (2 : ℝ) =
      ∫ t, |D.action_2 k δ t| * summed_squared_fourier T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (prime_count_in_interval t)])
  calc ∫ t, |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))
      = ∫ t, √(|D.action_2 k δ t| * summed_squared_fourier T F t) * √(|D.action_2 k δ t| * summed_squared_fourier T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.action_2 k δ t| * summed_squared_fourier T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.action_2 k δ t| * summed_squared_fourier T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF action_end
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end fourier_energy_bounds

open fourier_energy_bounds in
theorem analytic_input_data.energy_subadditivity_spectral_character_approximation (D : analytic_input_data sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.enreal_integral_bound T δ (P + Q) ≤ 2 * D.enreal_integral_bound T δ P + 2 * D.enreal_integral_bound T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurable_wavelet_energy_product D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurable_wavelet_energy_product D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurable_wavelet_energy_product D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.action_2 k δ t| * summed_squared_fourier T P t := mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _)
    have hz : 0 ≤ |D.action_2 k δ t| * summed_squared_fourier T Q t := mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (energy_sum_bound hP hQ t) (abs_nonneg (D.action_2 k δ t))
    calc ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.action_2 k δ t| * summed_squared_fourier T P t) +
            2 * (|D.action_2 k δ t| * summed_squared_fourier T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.enreal_integral_bound T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * summed_squared_fourier T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open fourier_energy_bounds in
theorem analytic_input_data.delta_perturbation_additivity_bound (D : analytic_input_data sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_witness_36 : D.enreal_integral_bound T δ F ≠ ⊤) (h_bound_42 : D.enreal_integral_bound T δ P ≠ ⊤) :
    |D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ (F + P) - D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F| ≤
      D.total_coefficient_norm * (2 * √((D.enreal_integral_bound T δ F).toReal * (D.enreal_integral_bound T δ P).toReal) +
        (D.enreal_integral_bound T δ P).toReal) := by
  have abs_fp_eq_fp : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have integral_ne_top : D.enreal_integral_bound T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_witness_36,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_bound_42⟩) (D.energy_subadditivity_spectral_character_approximation hF hP)
  have diff : D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ (F + P) - D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F =
      ∑ k, ∫ t, (D.action_2 k δ t * (D.dirichlet_cross_term T k (F + P) (F + P) t).re -
        D.action_2 k δ t * (D.dirichlet_cross_term T k F F t).re) := by
    unfold analytic_input_data.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrable_wavelet_quadratic_real_part D k abs_fp_eq_fp integral_ne_top) (integrable_wavelet_quadratic_real_part D k hF h_witness_36)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.action_2 k δ t| * summed_squared_fourier T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (summed_squared_nonneg _ _ _)
  have tower_self_domination : ∀ k, ∫ t, |D.action_2 k δ t| * summed_squared_fourier T F t ≤ (D.enreal_integral_bound T δ F).toReal := by
    intro k
    rw [energy_decomposition_sum D hF h_witness_36]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.action_2 k δ t| * summed_squared_fourier T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have h_alg_elem_bound : ∀ k, ∫ t, |D.action_2 k δ t| * summed_squared_fourier T P t ≤ (D.enreal_integral_bound T δ P).toReal := by
    intro k
    rw [energy_decomposition_sum D hP h_bound_42]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.action_2 k δ t| * summed_squared_fourier T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, analytic_input_data.total_coefficient_norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrable_wavelet_energy_geometric_mean D k hF hP h_witness_36 h_bound_42
  have hw := integrable_wavelet_energy_product D hP h_bound_42 k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))) +
        |D.action_2 k δ t| * summed_squared_fourier T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.action_2 k δ t * (D.dirichlet_cross_term T k (F + P) (F + P) t).re -
        D.action_2 k δ t * (D.dirichlet_cross_term T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))) +
            |D.action_2 k δ t| * summed_squared_fourier T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => quadratic_difference_bound D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.action_2 k δ t| * (√(summed_squared_fourier T F t) * √(summed_squared_fourier T P t))) +
            ∫ t, |D.action_2 k δ t| * summed_squared_fourier T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.enreal_integral_bound T δ F).toReal * √(D.enreal_integral_bound T δ P).toReal) +
            (D.enreal_integral_bound T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (h_alg_elem_bound k)) hA
        exact (cauchy_schwarz_integral_inequality D k hF hP h_witness_36 h_bound_42).trans (mul_le_mul (Real.sqrt_le_sqrt (tower_self_domination k))
          (Real.sqrt_le_sqrt (h_alg_elem_bound k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end spectral_character_approximation
