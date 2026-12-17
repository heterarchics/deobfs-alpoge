module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace spectral_character_approximation.gaussian_fourier_integral_bounds

open Complex MeasureTheory Filter Topology
open scoped Real

theorem gaussian_fourier_transform {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖∫ t : ℝ, cexp (I * x * t) * cexp (-(y : ℂ) * t ^ 2)‖ =
      √(π / y) * Real.exp (-(x ^ 2) / (4 * y)) := by
  have hb : 0 < (y : ℂ).re := by simpa using hy
  rw [fourierIntegral_gaussian hb, norm_mul]
  have h1 : ((π : ℂ) / (y : ℂ)) = ((π / y : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (-(x : ℂ) ^ 2 / (4 * (y : ℂ))) = ((-(x ^ 2) / (4 * y) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hy), norm_exp_ofReal,
    Real.sqrt_eq_rpow]
  norm_num

theorem gaussian_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => √(π / y) * Real.exp (-(x ^ 2) / (4 * y))) := by
  have h := (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * y))).const_mul (√(π / y))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  field_simp

theorem gaussian_integral_value {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, √(π / y) * Real.exp (-(x ^ 2) / (4 * y)) = 2 * π := by
  have h : ∀ x : ℝ, Real.exp (-(x ^ 2) / (4 * y)) = Real.exp (-(1 / (4 * y)) * x ^ 2) := by
    intro x; congr 1; field_simp
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hy.le)]
  have h3 : π / y * (π / (1 / (4 * y))) = (2 * π) ^ 2 := by field_simp; ring
  rw [h3, Real.sqrt_sq (by positivity)]

theorem double_integral_fourier_norm_sq (h : ℝ → ℝ) (t : ℝ) :
    ∫ w : ℝ × ℝ, ((h w.1 * h w.2 : ℝ) : ℂ) * cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t) =
      ((‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ) := by
  have existence_special_eigenvector : ∀ w : ℝ × ℝ, ((h w.1 * h w.2 : ℝ) : ℂ) * cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t) =
      ((h w.1 : ℂ) * cexp (t * w.1 * I)) * starRingEnd ℂ ((h w.2 : ℂ) * cexp (t * w.2 * I)) := by
    intro w
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I,
      mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [existence_special_eigenvector]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => (h u : ℂ) * cexp (t * u * I))
    (fun v : ℝ => starRingEnd ℂ ((h v : ℂ) * cexp (t * v * I))), integral_conj, mul_conj,
    normSq_eq_norm_sq]

theorem fourier_gaussian_integral_bound {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    (norm_inv_two_i_complex_le_one : Integrable fun u => h u ^ 2) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2) ∧
      ∫ t : ℝ, Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 ≤
        2 * π * ∫ u, h u ^ 2 := by
  set g : ℝ → ℝ := fun x => √(π / y) * Real.exp (-(x ^ 2) / (4 * y)) with hg
  set Φ : ℝ → ℝ × ℝ → ℂ := fun t w =>
    ((h w.1 * h w.2 : ℝ) : ℂ) * (cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t) * cexp (-(y : ℂ) * t ^ 2))
    with hΦ
  have e2 : ∀ t : ℝ, -(y : ℂ) * t ^ 2 = ((-y * t ^ 2 : ℝ) : ℂ) := fun t => by push_cast; ring
  have hnorm : ∀ t : ℝ, ∀ w : ℝ × ℝ, ‖Φ t w‖ = Real.exp (-y * t ^ 2) * (|h w.1| * |h w.2|) := by
    intro t w
    have e1 : I * ((w.1 - w.2 : ℝ) : ℂ) * t = (((w.1 - w.2) * t : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [hΦ, norm_mul, e1, e2, norm_exp_ofReal_mul_I, norm_exp_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    ring
  have hint : Integrable (Function.uncurry Φ)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have hb : Integrable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-y * z.1 ^ 2) * (|h z.2.1| * |h z.2.2|))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
      (integrable_exp_neg_mul_sq hy).mul_prod (hi.abs.mul_prod hi.abs)
    have hmeas : Measurable fun z : ℝ × (ℝ × ℝ) => ((h z.2.1 * h z.2.2 : ℝ) : ℂ) *
        (cexp (I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * z.1) * cexp (-(y : ℂ) * z.1 ^ 2)) := by
      fun_prop
    exact hb.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => (hnorm z.1 z.2).le)
  have hleft : ∀ t : ℝ, ∫ w : ℝ × ℝ, Φ t w =
      ((Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have hasFDeriv_re_of_hasDerivAt : ∀ w : ℝ × ℝ, Φ t w = cexp (-(y : ℂ) * t ^ 2) *
        (((h w.1 * h w.2 : ℝ) : ℂ) * cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t)) := by
      intro w; simp only [hΦ]; ring
    simp_rw [hasFDeriv_re_of_hasDerivAt]
    rw [integral_const_mul, double_integral_fourier_norm_sq h t, e2, ← ofReal_exp, ← ofReal_mul]
  have hright : ∀ w : ℝ × ℝ, ∫ t : ℝ, Φ t w = ((h w.1 * h w.2 : ℝ) : ℂ) *
      ∫ t : ℝ, cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t) * cexp (-(y : ℂ) * t ^ 2) := by
    intro w; simp only [hΦ]; rw [integral_const_mul]
  have hE : Integrable (fun t : ℝ =>
      ((Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ)) :=
    hint.integral_prod_left.congr (Eventually.of_forall fun t => hleft t)
  have h_alg_map_nonzero : Integrable (fun t : ℝ =>
      Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2) := by
    refine hE.norm.congr (Eventually.of_forall fun t => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  refine ⟨h_alg_map_nonzero, ?_⟩
  have hK : ∀ x : ℝ, ‖∫ t : ℝ, cexp (I * x * t) * cexp (-(y : ℂ) * t ^ 2)‖ = g x :=
    gaussian_fourier_transform hy
  have hgi : Integrable g := gaussian_integrable hy
  have hgint : ∫ x, g x = 2 * π := gaussian_integral_value hy
  have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; positivity
  have g_symmetric : ∀ x y : ℝ, g (x - y) = g (y - x) := fun x y => by
    simp only [hg]; rw [← neg_sub, neg_sq]
  have hB : Integrable (fun p : ℝ × ℝ => h p.2 ^ 2 * g (p.1 - p.2))
      ((volume : Measure ℝ).prod volume) := by
    simpa using norm_inv_two_i_complex_le_one.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hgi
  have hA : Integrable (fun p : ℝ × ℝ => h p.1 ^ 2 * g (p.1 - p.2))
      ((volume : Measure ℝ).prod volume) := by
    refine hB.swap.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]
    rw [g_symmetric]
  have hIB : ∫ p : ℝ × ℝ, h p.2 ^ 2 * g (p.1 - p.2) ∂((volume : Measure ℝ).prod volume) =
      2 * π * ∫ u, h u ^ 2 := by
    rw [integral_prod_symm _ hB]
    have opaque_X_property_from_group_data : ∀ v : ℝ, ∫ u : ℝ, h v ^ 2 * g (u - v) = h v ^ 2 * (2 * π) := by
      intro v
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => g x) v, hgint]
    simp only [opaque_X_property_from_group_data]
    rw [integral_mul_const]; ring
  have i_eq_map : ∫ p : ℝ × ℝ, h p.1 ^ 2 * g (p.1 - p.2) ∂((volume : Measure ℝ).prod volume) =
      2 * π * ∫ u, h u ^ 2 := by
    rw [← hIB, ← integral_prod_swap (fun p : ℝ × ℝ => h p.2 ^ 2 * g (p.1 - p.2))]
    congr 1; funext p
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [g_symmetric]
  have log_bound_8 : ((∫ t : ℝ, Real.exp (-y * t ^ 2) *
      ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ) =
      ∫ w : ℝ × ℝ, ((h w.1 * h w.2 : ℝ) : ℂ) *
        ∫ t : ℝ, cexp (I * ((w.1 - w.2 : ℝ) : ℂ) * t) * cexp (-(y : ℂ) * t ^ 2) := by
    rw [← integral_complex_ofReal]
    calc ∫ t : ℝ, ((Real.exp (-y * t ^ 2) *
          ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ)
        = ∫ t : ℝ, ∫ w : ℝ × ℝ, Φ t w := by
          congr 1; funext t; exact (hleft t).symm
      _ = ∫ w : ℝ × ℝ, ∫ t : ℝ, Φ t w := integral_integral_swap hint
      _ = _ := by congr 1; funext w; exact hright w
  calc ∫ t : ℝ, Real.exp (-y * t ^ 2) * ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2
      = ‖((∫ t : ℝ, Real.exp (-y * t ^ 2) *
          ‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun t => by positivity)]
    _ ≤ ∫ w : ℝ × ℝ, |h w.1 * h w.2| * g (w.1 - w.2) := by
        rw [log_bound_8]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1; funext w
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hK]
    _ ≤ ∫ w : ℝ × ℝ, (h w.1 ^ 2 * g (w.1 - w.2) + h w.2 ^ 2 * g (w.1 - w.2)) / 2
          ∂((volume : Measure ℝ).prod volume) := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hg0 _))
          ((hA.add hB).div_const 2) (Eventually.of_forall fun w => ?_)
        have hab : |h w.1 * h w.2| ≤ (h w.1 ^ 2 + h w.2 ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|h w.1| - |h w.2|), sq_abs (h w.1), sq_abs (h w.2)]
        have := mul_le_mul_of_nonneg_right hab (hg0 (w.1 - w.2))
        simp only
        linarith
    _ = 2 * π * ∫ u, h u ^ 2 := by
        rw [integral_div, integral_add hA hB, i_eq_map, hIB]; ring

theorem lintegral_bound_via_gaussian_limit {H : ℝ → ℂ} {B : ℝ}
    (hH : ∀ y : ℝ, 0 < y → Integrable (fun t : ℝ => Real.exp (-y * t ^ 2) * ‖H t‖ ^ 2) ∧
      ∫ t : ℝ, Real.exp (-y * t ^ 2) * ‖H t‖ ^ 2 ≤ B) :
    ∫⁻ t : ℝ, ENNReal.ofReal (‖H t‖ ^ 2) ≤ ENNReal.ofReal B := by
  have hy : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * t ^ 2) * ‖H t‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖H t‖ ^ 2))) := by
    intro t
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * t ^ 2) atTop (𝓝 (-0 * t ^ 2)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const _
    have h2 := ((Real.continuous_exp.tendsto _).comp h1).mul_const (‖H t‖ ^ 2)
    simpa using h2
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ n : ℕ, ∫⁻ t : ℝ,
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * t ^ 2) * ‖H t‖ ^ 2) ≤ ENNReal.ofReal B := by
    intro n
    obtain ⟨hI, hle⟩ := hH _ (hy n)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun t => by positivity)]
    exact ENNReal.ofReal_le_ofReal hle
  have hmeas : ∀ n : ℕ, AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * t ^ 2) * ‖H t‖ ^ 2)) := fun n =>
    (hH _ (hy n)).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc ∫⁻ t : ℝ, ENNReal.ofReal (‖H t‖ ^ 2)
      = ∫⁻ t : ℝ, liminf (fun n : ℕ =>
          ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * t ^ 2) * ‖H t‖ ^ 2)) atTop := by
        congr 1; funext t; exact ((hlim t).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ t : ℝ,
          ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * t ^ 2) * ‖H t‖ ^ 2)) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
        liminf_le_liminf (Eventually.of_forall homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
    _ = ENNReal.ofReal B := by simp

theorem lintegral_fourier_norm_sq_bound {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    (norm_inv_two_i_complex_le_one : Integrable fun u => h u ^ 2) :
    ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ u : ℝ, (h u : ℂ) * cexp (t * u * I)‖ ^ 2) ≤
      ENNReal.ofReal (2 * π * ∫ u, h u ^ 2) :=
  lintegral_bound_via_gaussian_limit fun _ hy => fourier_gaussian_integral_bound hm hi norm_inv_two_i_complex_le_one hy

end spectral_character_approximation.gaussian_fourier_integral_bounds
