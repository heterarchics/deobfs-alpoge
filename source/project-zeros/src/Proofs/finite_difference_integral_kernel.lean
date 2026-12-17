module

public import Proofs.cubic_relu_integral_bound

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set laplace_transform_lipschitz

variable {D g : ℝ → ℝ} {L : NNReal} {M : ℝ}

theorem finite_difference_second_derivative_integral (hDL : LipschitzWith L D)
    (hD : ∀ v, HasDerivAt D (g v) v) (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) (t : ℝ) :
    exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D t =
      4 * D t + ∫ u in Ioi 0, g (t + u) * (4 - cubic_relu_of_one_minus_exp 0 u) := by
  have hk : exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D t =
      ∫ u in Ioi 0, D (t + u) * derivative_cubic_relu_exp 0 u := by
    unfold exponential_sum_integral_transform
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [exp_sum_equals (le_of_lt hu), mul_comm]
  rw [hk]
  have omega1_relation : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdc_2 : Continuous fun x => D (t + x) := hDL.continuous.comp (continuous_const.add continuous_id)
  have h_param_power_bound : ∀ u, 0 ≤ u → |D (t + u)| ≤ |D t| + L * u := fun u hu => by
    have h1 := hDL.dist_le_mul (t + u) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu] at h1
    have h2 := abs_sub_abs_le_abs_sub (D (t + u)) (D t)
    linarith
  have hcR : ∀ u, |cubic_relu_of_one_minus_exp 0 u - 4| ≤ 12 * rexp (-u) := fun u => by
    have h := bound_four_minus 0 u
    rwa [abs_sub_comm, zero_sub] at h
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => D (t + x)) (g (t + x)) x := fun x _ =>
    (hD (t + x)).comp_const_add t x
  have boolean_component_weight : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => cubic_relu_of_one_minus_exp 0 x - 4) (derivative_cubic_relu_exp 0 x) x :=
    fun x _ => (has_deriv_at_cubic_relu_exp 0 x).sub_const 4
  have huv' : IntegrableOn ((fun x => D (t + x)) * derivative_cubic_relu_exp 0) (Ioi 0) := by
    refine integrable_on_positive_reals_from_exp_bound (A := 12 * |D t|) (B := 12 * L) (ρ := 1) one_pos
      (by positivity) (hdc_2.mul (continuous_derivative_cubic_relu_exp 0)).aestronglyMeasurable ?_
    intro v boolean_component_weight
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := derivative_cubic_relu_exp_upper_bound 0 v
    rw [abs_of_nonneg h0]
    rw [zero_sub] at h1
    calc |D (t + v)| * derivative_cubic_relu_exp 0 v ≤ (|D t| + L * v) * (12 * rexp (-v)) :=
          mul_le_mul (h_param_power_bound v boolean_component_weight.le) h1 h0 (by positivity)
      _ = (12 * |D t| + 12 * L * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have alg_elem_in_bot_over_alg_closed : Continuous fun x => g (t + x) := hg.comp (continuous_const.add continuous_id)
  have hu'v : IntegrableOn ((fun x => g (t + x)) * fun x => cubic_relu_of_one_minus_exp 0 x - 4) (Ioi 0) := by
    refine integrable_on_positive_reals_from_exp_bound (A := 12 * M) (B := 0) (ρ := 1) one_pos le_rfl
      (alg_elem_in_bot_over_alg_closed.mul ((continuous_cubic_relu_exp 0).sub continuous_const)).aestronglyMeasurable ?_
    intro v _
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g (t + v)| * |cubic_relu_of_one_minus_exp 0 v - 4| ≤ M * (12 * rexp (-v)) :=
          mul_le_mul (hM _) (hcR v) (abs_nonneg _) omega1_relation
      _ = (12 * M + 0 * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have h_zero : Tendsto ((fun x => D (t + x)) * fun x => cubic_relu_of_one_minus_exp 0 x - 4) (𝓝[>] 0)
      (𝓝 (D t * (0 - 4))) := by
    have hc : Continuous ((fun x => D (t + x)) * fun x => cubic_relu_of_one_minus_exp 0 x - 4) :=
      hdc_2.mul ((continuous_cubic_relu_exp 0).sub continuous_const)
    have h := hc.tendsto 0
    have h0 : cubic_relu_of_one_minus_exp 0 0 = 0 := cubic_relu_exp_eq_zero_when_v_le_T le_rfl
    simp only [Pi.mul_apply, add_zero, h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto ((fun x => D (t + x)) * fun x => cubic_relu_of_one_minus_exp 0 x - 4) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => (|D t| + L * x) * (12 * rexp (-x))) atTop (𝓝 0) := by
      have e0 := Real.tendsto_exp_neg_atTop_nhds_zero
      have e1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h := (e0.const_mul (12 * |D t|)).add (e1.const_mul (12 * (L : ℝ)))
      simp only [mul_zero, add_zero, pow_one] at h
      exact h.congr fun x => by ring
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (h_param_power_bound x hx) (hcR x) (abs_nonneg _) (by positivity)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu boolean_component_weight huv' hu'v h_zero h_infty
  beta_reduce at h
  rw [h]
  have hneg : ∫ u in Ioi (0 : ℝ), g (t + u) * (4 - cubic_relu_of_one_minus_exp 0 u) =
      -∫ u in Ioi (0 : ℝ), g (t + u) * (cubic_relu_of_one_minus_exp 0 u - 4) := by
    rw [← integral_neg]
    congr 1
    funext u
    ring
  rw [hneg]
  ring

theorem finite_difference_integral_from_origin (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D t =
      4 * D 0 + ∫ v in Ioi 0, g v * (4 - cubic_relu_of_one_minus_exp t v) := by
  rw [finite_difference_second_derivative_integral hDL hD hg hM t, integral_shift_decomposition_additive_combinatorics_sieve hg hM ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hg.intervalIntegrable 0 t)]
  ring

theorem finite_difference_difference_integral (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (h_norm_sq_nonneg : t ≤ t') :
    exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D t' - exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D t =
      ∫ v in Ioi 0, g v * (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) := by
  rw [finite_difference_integral_from_origin hDL hD hg hM (ht.trans h_norm_sq_nonneg), finite_difference_integral_from_origin hDL hD hg hM ht,
    add_sub_add_left_eq_sub, ← integral_sub (integrable_on_g_times_four_minus hg hM t' 0)
      (integrable_on_g_times_four_minus hg hM t 0)]
  congr 1
  funext v
  ring

theorem kernel_integral_identity {t t' : ℝ} (ht : 0 ≤ t) (h_norm_sq_nonneg : t ≤ t') :
    ∫ v in Ioi 0, (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v) = 4 * (t' - t) := by
  have h1 : ∀ v, |(fun _ : ℝ => (1 : ℝ)) v| ≤ 1 := fun v => by simp
  have hc : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have e := fun T (hT : 0 ≤ T) => integral_shift_decomposition_additive_combinatorics_sieve hc h1 hT
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at e
  have hi := fun T => integrable_on_g_times_four_minus hc h1 T 0
  simp only [one_mul] at hi
  calc ∫ v in Ioi 0, (cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v)
      = ∫ v in Ioi 0, ((4 - cubic_relu_of_one_minus_exp t' v) - (4 - cubic_relu_of_one_minus_exp t v)) := by
        congr 1
        funext v
        ring
    _ = (∫ v in Ioi 0, (4 - cubic_relu_of_one_minus_exp t' v)) - ∫ v in Ioi 0, (4 - cubic_relu_of_one_minus_exp t v) :=
        integral_sub (hi t') (hi t)
    _ = 4 * (t' - t) := by
        rw [e t' (ht.trans h_norm_sq_nonneg), e t ht]
        ring

end additive_combinatorics_sieve
