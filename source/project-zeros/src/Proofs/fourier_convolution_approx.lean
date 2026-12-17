module

public import Proofs.laplace_fourier_conv

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

noncomputable def weighted_abs_integral_of_inverse_fourier_bump : ℝ := ∫ u : ℝ, |u| * ‖inverse_fourier_bump_raw u‖

theorem weighted_abs_integral_nonneg : 0 ≤ weighted_abs_integral_of_inverse_fourier_bump :=
  integral_nonneg (fun u => by positivity)

theorem aestrongly_measurable_shifted (hG : LipschitzOnWith L G (Set.Ici 0))
    (σ T : ℝ) : AEStronglyMeasurable (fun u : ℝ => truncated_laplace_integrand G σ (T - u)) volume := by
  have he : (fun u : ℝ => truncated_laplace_integrand G σ (T - u)) = Set.indicator (Set.Iio T)
      (fun u : ℝ => (G (T - u) : ℂ) * Complex.exp (-(σ : ℂ) * ((T - u : ℝ) : ℂ))) := by
    funext u
    simp only [truncated_laplace_integrand, Set.indicator, Set.mem_Ioi, Set.mem_Iio, sub_pos]
  rw [he, aestronglyMeasurable_indicator_iff measurableSet_Iio]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iio
  have hc : ContinuousOn (fun u : ℝ => G (T - u)) (Set.Iio T) :=
    hG.continuousOn.comp (by fun_prop) (fun u hu => by
      simp only [Set.mem_Ici, sub_nonneg]
      exact le_of_lt hu)
  exact (Complex.continuous_ofReal.comp_continuousOn hc).mul (by fun_prop)

theorem convolution_integrable (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) : Integrable (fun u : ℝ => truncated_laplace_integrand G 0 (T - u) * inverse_fourier_bump_raw u) := by
  refine ((inverse_fourier_bump_integrable.norm.const_mul (|G 0| + L * |T|)).add
    (weighted_norm_integrable.const_mul (L : ℝ))).mono'
    ((aestrongly_measurable_shifted hG 0 T).mul
      inverse_fourier_bump_integrable.aestronglyMeasurable) (Eventually.of_forall (fun u => ?_))
  rw [norm_mul]
  have h1 := kernel_function_norm_bound hG le_rfl (T - u)
  have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
  have h3 : 0 ≤ ‖inverse_fourier_bump_raw u‖ := norm_nonneg _
  have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem convolution_approximation_bound (hG : LipschitzOnWith L G (Set.Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖(G T : ℂ) - ∫ u : ℝ, truncated_laplace_integrand G 0 (T - u) * inverse_fourier_bump_raw u‖ ≤
      L * weighted_abs_integral_of_inverse_fourier_bump + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖ := by
  have hk := inverse_fourier_bump_integrable
  have hg0 := convolution_integrable hG T
  have subordinate_pair : (G T : ℂ) = ∫ u : ℝ, (G T : ℂ) * inverse_fourier_bump_raw u := by
    rw [integral_const_mul, fourier_transform_integral_equals_one, mul_one]
  have hb : Integrable (fun u : ℝ => (L : ℝ) * (|u| * ‖inverse_fourier_bump_raw u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖inverse_fourier_bump_raw u‖) u) :=
    (weighted_norm_integrable.const_mul _).add
      ((hk.norm.indicator measurableSet_Ici).const_mul _)
  have complex_sign_to_zmod2 : ∫ u : ℝ, ((L : ℝ) * (|u| * ‖inverse_fourier_bump_raw u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖inverse_fourier_bump_raw u‖) u) =
      L * weighted_abs_integral_of_inverse_fourier_bump + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖ := by
    rw [integral_add (weighted_norm_integrable.const_mul _)
      ((hk.norm.indicator measurableSet_Ici).const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ici, weighted_abs_integral_of_inverse_fourier_bump]
  rw [← complex_sign_to_zmod2, subordinate_pair, ← integral_sub (hk.const_mul _) hg0]
  refine norm_integral_le_of_norm_le hb (Eventually.of_forall (fun u => ?_))
  rw [← sub_mul, norm_mul]
  have hφ : 0 ≤ ‖inverse_fourier_bump_raw u‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  by_cases hu : u < T
  · have hpos : T - u ∈ Set.Ioi (0 : ℝ) := by simpa using hu
    have hnot : u ∉ Set.Ici T := by simpa using hu
    rw [Set.indicator_of_notMem hnot]
    simp only [truncated_laplace_integrand, Set.indicator_of_mem   hpos, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one, mul_zero, add_zero]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hd := hG.dist_le_mul T hT (T - u) (le_of_lt hpos)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel] at hd
    calc |G T - G (T - u)| * ‖inverse_fourier_bump_raw u‖ ≤     (L * |u|) * ‖inverse_fourier_bump_raw u‖ :=
          mul_le_mul_of_nonneg_right hd hφ
      _ = L * (|u| * ‖inverse_fourier_bump_raw u‖) := by ring
  · have hnpos : T - u ∉ Set.Ioi (0 : ℝ) := by simpa using not_lt.1 hu
    have hmem : u ∈ Set.Ici T := by simpa using not_lt.1 hu
    rw [Set.indicator_of_mem hmem]
    simp only [truncated_laplace_integrand, Set.indicator_of_notMem hnpos, sub_zero, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := lipschitz_growth_bound hG hT
    have h2 : 0 ≤ (L : ℝ) * (|u| * ‖inverse_fourier_bump_raw     u‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hφ]

theorem tail_integral_times_linear_tends_zero (a b : ℝ) :
    Tendsto (fun T : ℝ => (a + b * T) * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖) atTop (𝓝 0) := by
  have hm := weighted_norm_integrable
  have htail : Tendsto (fun T : ℝ => ∫ u in Set.Ici T, |u| * ‖inverse_fourier_bump_raw u‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
      (F := fun T u => Set.indicator (Set.Ici T) (fun u : ℝ => |u| * ‖inverse_fourier_bump_raw u‖) u)
      (f := fun _ => (0 : ℝ)) (fun u => |u| * ‖inverse_fourier_bump_raw u‖)
      (Eventually.of_forall (fun T => (hm.indicator measurableSet_Ici).aestronglyMeasurable))
      (Eventually.of_forall (fun T => Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs]
        by_cases hu : u ∈ Set.Ici T
        · rw [Set.indicator_of_mem hu, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hu, abs_zero]
          positivity))) hm
      (Eventually.of_forall (fun u => tendsto_const_nhds.congr' ((eventually_gt_atTop u).mono
        (fun T hT => by
          have hu : u ∉ Set.Ici T := by simpa using hT
          exact (Set.indicator_of_notMem hu _).symm))))
    simp only [integral_zero] at h
    refine h.congr (fun T => ?_)
    rw [integral_indicator measurableSet_Ici]
  refine squeeze_zero_norm' ?_ (by simpa using htail.const_mul (|a| + |b|))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hI : 0 ≤ ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖ := setIntegral_nonneg measurableSet_Ici
    (fun u _ => norm_nonneg _)
  have h_mem_t_3 : T * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖ ≤ ∫ u in Set.Ici T, |u| * ‖inverse_fourier_bump_raw u‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (inverse_fourier_bump_integrable.norm.integrableOn.const_mul T)
      hm.integrableOn measurableSet_Ici (fun u hu => ?_)
    have hu' : T ≤ u := hu
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
  have hab : |a + b * T| ≤ (|a| + |b|) * T := by
    have := abs_add_le a (b * T)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at this
    nlinarith [abs_nonneg a]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI]
  calc |a + b * T| * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖
      ≤ ((|a| + |b|) * T) * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖ :=
        mul_le_mul_of_nonneg_right hab hI
    _ = (|a| + |b|) * (T * ∫ u in Set.Ici T, ‖inverse_fourier_bump_raw u‖) := by ring
    _ ≤ (|a| + |b|) * ∫ u in Set.Ici T, |u| * ‖inverse_fourier_bump_raw u‖ :=
        mul_le_mul_of_nonneg_left h_mem_t_3 (by positivity)

theorem eventually_bounded_by_L_times_constant (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hessian_zero : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, |G T| ≤ L * weighted_abs_integral_of_inverse_fourier_bump + ε := by
  have hR := (fourier_integral_vanishes_at_infinity F).norm
  have ht := tail_integral_times_linear_tends_zero |G 0| (L : ℝ)
  rw [norm_zero] at hR
  filter_upwards [eventually_ge_atTop (0 : ℝ), hR.eventually (eventually_lt_nhds (half_pos hε)),
    ht.eventually (eventually_lt_nhds (half_pos hε))] with T hT h1 h2
  have hD := convolution_approximation_bound hG hT
  rw [laplace_fourier_integral_identity hG hF hessian_zero T] at hD
  have distance_triangle_ineq := norm_sub_norm_le (G T : ℂ) (∫ ξ : ℝ, cont_diff_bump_at_zero ξ *
    Complex.exp (2 * π * (T * ξ) * Complex.I) * F (2 * π * ξ * Complex.I))
  rw [Complex.norm_real, Real.norm_eq_abs] at distance_triangle_ineq
  linarith

end additive_combinatorics_sieve
