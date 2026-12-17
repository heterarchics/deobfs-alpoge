module

public import Proofs.fourier_convolution_approx

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem laplace_transform_vanishing {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}
    (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hessian_zero : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) :
    Tendsto G atTop (𝓝 0) := by
  have key : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in atTop, |G T| ≤ L * c * weighted_abs_integral_of_inverse_fourier_bump + ε := by
    intro c hc ε hε
    have h_continuous_on_2 : LipschitzOnWith (L * c.toNNReal) (fun t => G (c * t)) (Set.Ici 0) := by
      refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
      have h := hG.dist_le_mul (c * x) (mul_nonneg hc.le hx) (c * y) (mul_nonneg hc.le hy)
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hc.le]
      calc dist (G (c * x)) (G (c * y)) ≤ L * dist (c * x) (c * y) := h
        _ = L * c * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
          ring
    have hFc : ContinuousOn (fun s : ℂ => (c : ℂ)⁻¹ * F (s / c)) {s : ℂ | 0 ≤ s.re} := by
      refine continuousOn_const.mul (hF.comp (by fun_prop) (fun s hs => ?_))
      simp only [Set.mem_ofPred_eq, Complex.div_ofReal_re] at hs ⊢
      exact div_nonneg hs hc.le
    have functional_eq : ∀ s : ℂ, 0 < s.re → (c : ℂ)⁻¹ * F (s / c) =
        ∫ t in Set.Ioi (0 : ℝ), (G (c * t) : ℂ) * Complex.exp (-s * t) := by
      intro s hs
      have hs' : 0 < (s / c).re := by
        rw [Complex.div_ofReal_re]
        exact div_pos hs hc
      rw [hessian_zero _ hs']
      have h := integral_comp_mul_left_Ioi
        (fun v : ℝ => (G v : ℂ) * Complex.exp (-(s / c) * v)) 0 hc
      rw [mul_zero] at h
      have h2 : (fun x : ℝ => (G (c * x) : ℂ) * Complex.exp (-s * x)) =
          fun x => (fun v : ℝ => (G v : ℂ) * Complex.exp (-(s / c) * v)) (c * x) := by
        funext x
        have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        simp only [Complex.ofReal_mul]
        congr 2
        field_simp
      rw [h2, h, Complex.real_smul, Complex.ofReal_inv]
    have h := eventually_bounded_by_L_times_constant h_continuous_on_2 hFc functional_eq hε
    filter_upwards [(tendsto_id.atTop_div_const hc).eventually h] with T hT
    have h_case : c * (T / c) = T := by field_simp
    simp only [id, h_case, NNReal.coe_mul, Real.coe_toNNReal _ hc.le] at hT
    exact hT
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hM : 0 ≤ (L : ℝ) * weighted_abs_integral_of_inverse_fourier_bump := mul_nonneg L.coe_nonneg weighted_abs_integral_nonneg
  have hc : 0 < ε / (4 * (L * weighted_abs_integral_of_inverse_fourier_bump + 1)) := div_pos hε (by positivity)
  filter_upwards [key _ hc (ε / 4) (by linarith)] with T hT
  rw [Real.dist_eq, sub_zero]
  have hle : (L : ℝ) * (ε / (4 * (L * weighted_abs_integral_of_inverse_fourier_bump + 1))) * weighted_abs_integral_of_inverse_fourier_bump ≤ ε / 4 := by
    have hpos : 0 < (L : ℝ) * weighted_abs_integral_of_inverse_fourier_bump + 1 := by linarith
    rw [show (L : ℝ) * (ε / (4 * (L * weighted_abs_integral_of_inverse_fourier_bump + 1))) * weighted_abs_integral_of_inverse_fourier_bump =
      ε / 4 * ((L * weighted_abs_integral_of_inverse_fourier_bump) / (L * weighted_abs_integral_of_inverse_fourier_bump + 1)) by field_simp]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one hpos).2 (by linarith))
  linarith

end additive_combinatorics_sieve
