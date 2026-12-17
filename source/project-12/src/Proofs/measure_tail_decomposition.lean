module

public import Proofs.ceil_power_scale
import Proofs.measure_call_determination

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function

section vanishing_derivative_condition
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem tail_difference_derivative (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ) {b : ℝ}
    (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have lim : Tendsto (fun ξ : ℝ => α * ξ⁻¹ - (2 * α * b + β)) atTop (𝓝 (α * 0 - (2 * α * b + β))) :=
    (tendsto_inv_atTop_zero.const_mul α).sub_const _
  rw [mul_zero, zero_sub] at lim
  refine tendsto_nhds_unique ((call_option_measure_moments.tendsto_call_approximation_of_measure hν b).sub (call_option_measure_moments.tendsto_call_approximation_of_measure hν' b)) (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.2 hb.1))] with ξ hξ h
  have h₁ := e b ⟨hb.1.le, hb.2⟩
  have h₂ := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hξ]⟩
  have h₃ : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ.ne'
  linear_combination ξ * h₁ - ξ * h₂ - (α * ξ⁻¹ - (2 * α * b + β)) * h₃
omit [IsFiniteMeasure ν] in
theorem tail_equals_total_below_support (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr ((show ∀ᵐ a ∂ν, a ∈ Ico 1 q from h).mono fun _ ha => eq_true (hb.trans ha.1))
omit [IsFiniteMeasure ν] in
theorem tail_zero_above_support (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  have sub : Ici b ⊆ (Ico 1 q)ᶜ := fun a ha ha' => (hb.trans ha).not_gt ha'.2
  rw [measureReal_def, measure_mono_null sub h, ENNReal.toReal_zero]
theorem measure_decomposition_linear_tail (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply measurableSet_Ici, inter_comm,
    Ico_inter_Ici, Real.volume_real_Ico]
  rcases le_total b 1 with hb | hb
  · rw [tail_equals_total_below_support h hb, tail_equals_total_below_support h' hb, ← tail_equals_total_below_support h le_rfl, ← tail_equals_total_below_support h' le_rfl,
      e 1 ⟨le_rfl, hq⟩, max_eq_left hb, max_eq_left (sub_nonneg.2 hq)]
  rw [max_eq_right hb]
  rcases le_total b q with hb' | hb'
  · rw [e b ⟨hb, hb'⟩, max_eq_left (sub_nonneg.2 hb')]
  · rw [tail_zero_above_support h hb', tail_zero_above_support h' hb', max_eq_right (sub_nonpos.2 hb'), mul_zero, add_zero]
end vanishing_derivative_condition

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a

variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem wt_support_subset : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous _ _ h
theorem identity_integrable_under_m : Integrable (fun a => a) m :=
  bounded_on_implies_integrable h measurable_id p fun _ ha => (abs_of_pos (one_pos.trans_le ha.1)).trans_le ha.2.le
theorem wt_is_finite_measure : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (identity_integrable_under_m h).2
omit [IsFiniteMeasure m] in
theorem wt_integral_formula_approximation_error_and_difference_quotients (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
  simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.1), smul_eq_mul]
omit [IsFiniteMeasure m] in
theorem wt_integral_inverse : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [wt_integral_formula_approximation_error_and_difference_quotients h, ← mul_one (m.real univ), ← smul_eq_mul, ← integral_const]
  exact integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha =>
    mul_inv_cancel₀ (one_pos.trans_le ha.1).ne')
omit [IsFiniteMeasure m] in
theorem withDensity_inv_eq_original : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same ENNReal.measurable_ofReal
    ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun _ ha => (ENNReal.ofReal_pos.2 (one_pos.trans_le ha.1)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)
theorem integrable_inv_under_m : Integrable (fun a => a⁻¹) m :=
  bounded_on_implies_integrable h measurable_inv 1 fun _ ha =>
    (abs_of_pos (inv_pos.2 (one_pos.trans_le ha.1))).trans_le (inv_le_one_of_one_le₀ ha.1)

variable [Fact p.Prime]
omit h in
theorem squared_expression_identity_approximation_error_and_difference_quotients_2 {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    approx_error p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := p_gt_one_approximation_error_and_difference_quotients
  have hl₀ : 0 < l := one_pos.trans_le hl.1
  rw [approx_error_sq_eq]
  rcases le_or_gt l μ with hle | hlt
  · rw [round_up_unit_interval hl₀ hle (by nlinarith [hμ.2, hl.1]), max_eq_left (sub_nonneg.2 hle)]
    ring
  · rw [← round_up_scale_invariance (one_pos.trans_le hμ.1) hl₀.le,
      round_up_unit_interval hl₀ (by nlinarith [hμ.1, hl.2]) (by nlinarith), max_eq_right (sub_nonpos.2 hlt.le)]
    ring
theorem const_expansion {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).main_integral m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l + 2 * p ^ 2 * ∫ a, a ∂wt m -
      2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have := wt_is_finite_measure h
  have i₁ := integrable_inv_under_m (wt_support_subset h)
  have i₂ := identity_integrable_under_m (wt_support_subset h)
  have i₃ : Integrable (fun a : ℝ => max (a - l) 0) (wt m) :=
    (i₂.sub (integrable_const _)).sup (integrable_const 0)
  have e : ∫ a, ((p + 1) ^ 2 / 2 * l ^ 2 * a⁻¹ - 2 * (p + 1) * p * l + 2 * p ^ 2 * a -
      2 * (p + 1) * (p - 1) * max (a - l) 0 : ℝ) ∂wt m = (const (p := p) l).main_integral m := by
    rw [wt_integral_formula_approximation_error_and_difference_quotients h, gamma_integral_formula]
    refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
    have ha₀ : a ≠ 0 := (one_pos.trans_le ha.1).ne'
    change _ = 2 * approx_error p l a ^ 2
    rw [squared_expression_identity_approximation_error_and_difference_quotients_2 hl ha]
    field_simp
    ring
  rw [← e, integral_sub, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, wt_integral_inverse h, smul_eq_mul]
  · ring
  exacts [i₁.const_mul _, integrable_const _, (i₁.const_mul _).sub (integrable_const _), i₂.const_mul _,
    ((i₁.const_mul _).sub (integrable_const _)).add (i₂.const_mul _), i₃.const_mul _]

include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).main_integral m = (const (p := p) l).main_integral m')
include e
theorem wt_real_Ici_decomposition {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have := wt_is_finite_measure h
  have := wt_is_finite_measure h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 p_gt_one_approximation_error_and_difference_quotients
  have key := fun b hb => tail_difference_derivative (q := p) (b := b) (identity_integrable_under_m (wt_support_subset h)) (identity_integrable_under_m (wt_support_subset h'))
    (α := (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)))
    (β := -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)))
    (γ := p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1))) (fun l hl => by
      lift l to ℝ≥0 using zero_le_one.trans hl.1
      have h₁ := e l (NNReal.coe_pos.1 (one_pos.trans_le hl.1))
      rw [const_expansion h hl, const_expansion h' hl] at h₁
      field_simp
      linear_combination -2 * h₁) hb
  have h₁ := key p ⟨p_gt_one_approximation_error_and_difference_quotients, le_rfl⟩
  rw [tail_zero_above_support (wt_support_subset h) le_rfl, tail_zero_above_support (wt_support_subset h') le_rfl] at h₁
  have h₂ : (wt m).real univ - (wt m').real univ = (p + 1) * (m.real univ - m'.real univ) / 2 := by
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    field_simp at h₁
    exact mul_left_cancel₀ hp₀ (by linear_combination -h₁ / 4)
  rcases hb.1.eq_or_lt with rfl | hb₁
  · rw [tail_equals_total_below_support (wt_support_subset h) le_rfl, tail_equals_total_below_support (wt_support_subset h') le_rfl, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hp.ne', ← h₂, add_sub_cancel]
  · have h₃ := key b ⟨hb₁, hb.2⟩
    rw [h₂] at h₃
    rw [← sub_eq_iff_eq_add', h₃]
    field_simp
    ring
theorem measure_eq_of_total_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have := wt_is_finite_measure h
  have := wt_is_finite_measure h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 p_gt_one_approximation_error_and_difference_quotients
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    ⟨⟨_, div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by positivity)⟩, rfl⟩
  have hν := measure_decomposition_linear_tail (p_gt_one_approximation_error_and_difference_quotients (p := p)).le (wt_support_subset h) (wt_support_subset h') c fun b hb => hc ▸ wt_real_Ici_decomposition h h' e hb
  have hL : volume.restrict (Ico (1 : ℝ) p) (Ico 1 (p : ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have nonvanishing_log_representation : ∫ a in Ico (1 : ℝ) p, a⁻¹ = Real.log p := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le p_gt_one_approximation_error_and_difference_quotients.le, integral_inv, div_one]
    rw [uIcc_of_le p_gt_one_approximation_error_and_difference_quotients.le]
    exact fun h₀ => zero_lt_one.not_ge h₀.1
  have hΔ : m.real univ = m'.real univ + c * Real.log p := by
    rw [← wt_integral_inverse h, hν,
      integral_add_measure (integrable_inv_under_m (wt_support_subset h')) (integrable_inv_under_m hL).smul_measure_nnreal, wt_integral_inverse h',
      integral_smul_nnreal_measure, nonvanishing_log_representation, NNReal.smul_def, smul_eq_mul]
  have hlt := Real.lt_log_one_add_of_pos hp
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at hlt
  have hc₀ : c = 0 := by
    by_contra kernel_nonzero_3
    have hpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 kernel_nonzero_3)
    rw [eq_div_iff (by positivity), hΔ] at hc
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  rw [hc₀, zero_smul, add_zero] at hν
  rw [← withDensity_inv_eq_original h, hν, withDensity_inv_eq_original h']

theorem measure_eq_of_lintegral_agree_on_interval : m = m' :=
  (le_total (m'.real univ) (m.real univ)).elim (measure_eq_of_total_le h h' e)
    fun hle => (measure_eq_of_total_le h' h (fun l hl => (e l hl).symm) hle).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
