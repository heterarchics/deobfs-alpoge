module

public import Proofs.lipschitz_laplace_convolution

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem continuity_of_kernel_function (G : ℝ → ℝ) (t : ℝ) :
    Continuous (fun σ : ℝ => truncated_laplace_integrand G σ t) := by
  unfold truncated_laplace_integrand
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    fun_prop
  · simp only [Set.indicator_of_notMem ht]
    exact continuous_const

theorem kernel_function_norm_bound (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) : ‖truncated_laplace_integrand G σ t‖ ≤ |G 0| + L * |t| := by
  have h0 : 0 ≤ |G 0| + L * |t| := by positivity
  unfold truncated_laplace_integrand
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hasFDeriv_re_of_hasDerivAt : (-(σ : ℂ) * (t : ℂ)).re = -σ * t := by simp
    rw [hasFDeriv_re_of_hasDerivAt]
    have ht' : 0 < t := ht
    have h1 : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := lipschitz_growth_bound hG ht'.le
    rw [abs_of_pos ht']
    calc |G t| * Real.exp (-σ * t) ≤ |G t| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |G 0| + L * t := by linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact h0

theorem tendsto_convolution_as_sigma_goes_to_zero (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ u : ℝ, truncated_laplace_integrand G σ (T - u) * inverse_fourier_bump_raw u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, truncated_laplace_integrand G 0 (T - u) * inverse_fourier_bump_raw u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (|G 0| + L * |T|) * ‖inverse_fourier_bump_raw u‖ + L * (|u| * ‖inverse_fourier_bump_raw u‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((truncated_laplace_integrable hG hσ).comp_sub_left T).aestronglyMeasurable.mul
      inverse_fourier_bump_integrable.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall (fun u => ?_)
    rw [norm_mul]
    have h1 := kernel_function_norm_bound hG (le_of_lt hσ) (T - u)
    have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
    have h3 : 0 ≤ ‖inverse_fourier_bump_raw u‖ := norm_nonneg _
    have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  · exact (inverse_fourier_bump_integrable.norm.const_mul _).add
      (weighted_norm_integrable.const_mul _)
  · refine Eventually.of_forall (fun u => ?_)
    exact (((continuity_of_kernel_function G (T - u)).tendsto 0).mono_left
      nhdsWithin_le_nhds).mul_const _

theorem tendsto_fourier_integral_as_sigma_goes_to_zero (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ ξ : ℝ, cont_diff_bump_at_zero ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, cont_diff_bump_at_zero ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I))) := by
  set K : Set ℂ := (fun z : ℝ × ℝ => (z.1 : ℂ) + 2 * π * z.2 * Complex.I) ''
    (Set.Icc 0 1 ×ˢ tsupport cont_diff_bump_at_zero) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod bump_compact_support).image (by fun_prop)
  have hKs : K ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz.1.1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKs)
  have has_deriv_at_smul_single : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun ξ : ℝ => F (σ + 2 * π * ξ * Complex.I)) :=
    fun σ hσ => hF.comp_continuous (by fun_prop) (fun ξ => by simpa using hσ)
  have hint : Integrable (fun ξ : ℝ => B * ‖cont_diff_bump_at_zero ξ‖) :=
    bump_as_schwartz.integrable.norm.const_mul B
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖cont_diff_bump_at_zero ξ‖)
    ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((bump_continuous.mul (by fun_prop)).mul
      (has_deriv_at_smul_single σ (le_of_lt hσ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    refine Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have he : (2 * π * (T * ξ) * Complex.I : ℂ).re = 0 := by simp
    rw [he, Real.exp_zero, mul_one]
    by_cases hξ : ξ ∈ tsupport cont_diff_bump_at_zero
    · have hm : (σ : ℂ) + 2 * π * ξ * Complex.I ∈ K :=
        ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ hm) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hξ]
      simp
  · refine Eventually.of_forall (fun ξ => ?_)
    refine Tendsto.const_mul _ ?_
    have hmem : ((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I ∈ {s : ℂ | 0 ≤ s.re} := by simp
    have hc := (hF _ hmem).tendsto
    have is_unit_preserved_under_ring_map : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * ξ * Complex.I) (𝓝[>] 0)
        (𝓝[{s : ℂ | 0 ≤ s.re}] (((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
    have h := hc.comp is_unit_preserved_under_ring_map
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h

theorem laplace_fourier_integral_identity (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hessian_zero : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) (T : ℝ) :
    ∫ u : ℝ, truncated_laplace_integrand G 0 (T - u) * inverse_fourier_bump_raw u =
      ∫ ξ : ℝ, cont_diff_bump_at_zero ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I) := by
  refine tendsto_nhds_unique (tendsto_convolution_as_sigma_goes_to_zero hG T) ?_
  refine (tendsto_fourier_integral_as_sigma_goes_to_zero hF T).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (convolution_fourier_identity hG hessian_zero hσ T).symm

theorem fourier_integral_vanishes_at_infinity (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ => ∫ ξ : ℝ, cont_diff_bump_at_zero ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
      F (2 * π * ξ * Complex.I)) atTop (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ => cont_diff_bump_at_zero ξ * F (2 * π * ξ * Complex.I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr (fun T => ?_)
  simp only [Function.comp_apply]
  congr 1
  funext ξ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

end additive_combinatorics_sieve
