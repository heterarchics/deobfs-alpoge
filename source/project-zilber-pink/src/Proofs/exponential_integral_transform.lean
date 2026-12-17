module

public import Proofs.laplace_transform_integrability

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology laplace_transform_lipschitz

noncomputable def exponential_sum_integral_transform {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem integral_transform_nonneg_extension {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exponential_sum_integral_transform a r D t = exponential_sum_integral_transform a r (fun v => D (max v 0)) t := by
  unfold exponential_sum_integral_transform
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem integral_transform_linearity {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    exponential_sum_integral_transform a r D t = ∑ k, a k * laplace_transform_tail_integral (r k) D t := by
  unfold exponential_sum_integral_transform laplace_transform_tail_integral
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrable_exp_mul_lipschitz hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem integral_transform_lipschitz_preservation {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (exponential_sum_integral_transform a r D) (Set.Ici 0) := by
  have hL := lipschitz_on_with_max_extension hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, integral_transform_nonneg_extension a r D ht, integral_transform_nonneg_extension a r D ht',
    integral_transform_linearity hr hL ht, integral_transform_linearity hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact laplace_transform_lipschitz_bound hL (hr k) ht ht'

theorem integral_transform_asymptotic_limit {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (exponential_sum_integral_transform a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitz_on_with_max_extension hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v boolean_component_weight => by simp only [max_eq_left boolean_component_weight])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (laplace_transform_limit hL (hr k) hc').const_mul (a k)
  have complex_sign_to_zmod2 : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [complex_sign_to_zmod2]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [integral_transform_nonneg_extension a r D ht, integral_transform_linearity hr hL ht]

theorem laplace_transform_of_integral_transform {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (exponential_sum_integral_transform a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitz_on_with_max_extension hD
  have h_sigma_eval_sub : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have existence_special_eigenvector : ∀ t ∈ Set.Ioi (0 : ℝ), (exponential_sum_integral_transform a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((laplace_transform_tail_integral (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [integral_transform_nonneg_extension a r D ht'.le, integral_transform_linearity hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi existence_special_eigenvector, integral_finsetSum _ fun k _ =>
    (transform_laplace_integrability hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, transform_difference_formula hL (hr k) hs (hsr k), h_sigma_eval_sub s, h_sigma_eval_sub (r k)]
  ring

end additive_combinatorics_sieve
