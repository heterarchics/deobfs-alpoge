module

public import Proofs.ceil_power_scale_bounds
import Proofs.measure_call_option_identity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function
private theorem measure_ae_in_interval {q : ℝ} {m : Measure ℝ} (h : m (Ico 1 q)ᶜ = 0) : ∀ᵐ a ∂m, a ∈ Ico 1 q :=
  ae_iff.2 h
private theorem continuous_on_integrable {q : ℝ} {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 q)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 q)) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((measure_ae_in_interval h).mono fun _ ha => Ico_subset_Icc_self ha)]
  exact hf.integrableOn_compact isCompact_Icc
private theorem inverse_continuous_on_Icc {q : ℝ} : ContinuousOn (fun a : ℝ => a⁻¹) (Icc 1 q) :=
  continuousOn_inv₀.mono fun _ hx => (zero_lt_one.trans_le hx.1).ne'

section vanishing_derivative_condition
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem measure_difference_tail_formula (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ)
    {b : ℝ} (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have h1 := (call_option_measure_moments.call_option_price_tendsto hν b).sub (call_option_measure_moments.call_option_price_tendsto hν' b)
  have h2 : Tendsto (fun ξ : ℝ => α * (ξ⁻¹ - 2 * b) - β) atTop (𝓝 (α * (0 - 2 * b) - β)) :=
    ((tendsto_inv_atTop_zero.sub_const _).const_mul α).sub_const β
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  rw [tendsto_nhds_unique (h1.congr' ?_) h2]; ring
  filter_upwards [eventually_gt_atTop (b - 1)⁻¹] with ξ hξ
  have xi_ne_zero : 0 < ξ := (inv_pos.2 hb1).trans hξ
  have hinv : ξ⁻¹ < b - 1 := (inv_lt_comm₀ xi_ne_zero hb1).2 hξ
  have e1 := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 xi_ne_zero]⟩
  rw [← mul_sub, sub_sub_sub_comm, e1, e b ⟨hb.1.le, hb.2⟩]
  field_simp; ring
omit [IsFiniteMeasure ν] in
theorem measure_tail_full_below_one (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 fun _ hx => hb.trans hx.1) h))
omit [IsFiniteMeasure ν] in
theorem measure_vanishes_on_upper_ray (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  rw [measureReal_def, measure_mono_null (fun x (hx : x ∈ Ici b) (h2 : x ∈ Ico 1 q) =>
    not_le.2 (h2.2.trans_le hb) hx) h, ENNReal.toReal_zero]
theorem measure_decomposition_on_interval (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply₀ measurableSet_Ici.nullMeasurableSet]
  rcases le_total a 1 with ha | ha
  · rw [measure_tail_full_below_one h ha, measure_tail_full_below_one h' ha, ← measure_tail_full_below_one h le_rfl,
      ← measure_tail_full_below_one h' le_rfl, e 1 ⟨le_rfl, hq⟩,
      inter_eq_right.2 (show Ico 1 q ⊆ Ici a from fun _ hx => ha.trans hx.1),
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hq)]
  have hs : Ici a ∩ Ico 1 q = Ico a q := by
    show Ici a ∩ (Ici 1 ∩ Iio q) = _
    rw [← inter_assoc, inter_eq_left.2 (Ici_subset_Ici.2 ha)]; rfl
  rw [hs, Real.volume_real_Ico]
  rcases le_total a q with ha' | ha'
  · rw [e a ⟨ha, ha'⟩, max_eq_left (sub_nonneg.2 ha')]
  · rw [measure_vanishes_on_upper_ray h ha', measure_vanishes_on_upper_ray h' ha', max_eq_right (sub_nonpos.2 ha')]; simp

end vanishing_derivative_condition

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a
variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem wt_vanishes_outside_interval : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous m _ h
theorem identity_integrable : Integrable (fun a => a) m := continuous_on_integrable h continuousOn_id
theorem wt_is_finite_measure : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (identity_integrable h).2
omit [IsFiniteMeasure m] in
theorem integral_wrt_weighted_measure (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((measure_ae_in_interval h).mono fun a ha => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (zero_le_one.trans ha.1)]
omit [IsFiniteMeasure m] in
theorem integral_inverse_under_weighted : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_wrt_weighted_measure h, integral_congr_ae ((measure_ae_in_interval h).mono fun a ha =>
    mul_inv_cancel₀ (zero_lt_one.trans_le ha.1).ne')]
  simp
omit [IsFiniteMeasure m] in
theorem wt_with_inverse_density_is_m : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same₀ ENNReal.measurable_ofReal.aemeasurable
    ((measure_ae_in_interval h).mono fun _ ha => (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le ha.1)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
theorem inverse_integrable : Integrable (fun a => a⁻¹) m := continuous_on_integrable h inverse_continuous_on_Icc
variable [Fact p.Prime]
omit h in
theorem squared_expression_identity_approximation_error_and_difference_quotients_3 {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    approx_error p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := p_is_greater_than_one
  have h_last_bound_4 : 0 < l := zero_lt_one.trans_le hl.1
  rw [approx_error_sq_eq]
  rcases le_or_gt l μ with twelve_sum_le_mu | twelve_sum_le_mu
  · rw [round_down_at_base h_last_bound_4 twelve_sum_le_mu (hμ.2.trans_le (le_mul_of_one_le_right (by linarith) hl.1)),
      max_eq_left (sub_nonneg.2 twelve_sum_le_mu)]; ring
  · rw [round_eq_power (n := 1) h_last_bound_4 (zero_lt_one.trans_le hμ.1)
      (by rw [zpow_one]; nlinarith [hl.2, hμ.1])
      (by rw [zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left twelve_sum_le_mu (by linarith)), zpow_one,
      max_eq_right (by linarith)]; ring
theorem const_functional_expansion {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).integral_quadratic_expression m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l +
      2 * p ^ 2 * ∫ a, a ∂wt m - 2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have key : ∫ μ, 2 * approx_error p ((const (p := p) l).1 μ) μ ^ 2 ∂m =
      ∫ μ, ((p + 1) ^ 2 / 2 * (l : ℝ) ^ 2 - 2 * (p + 1) * p * l * μ + 2 * p ^ 2 * (μ * μ)
        - 2 * (p + 1) * (p - 1) * (μ * max (μ - l) 0)) ∂m := by
    refine integral_congr_ae ((measure_ae_in_interval h).mono fun μ hμ => ?_)
    change 2 * approx_error p (l : ℝ) μ ^ 2 = _
    rw [squared_expression_identity_approximation_error_and_difference_quotients_3 hl hμ]; ring
  have iterate_three_eq_compose : (wt m).real univ = ∫ a, a ∂m := by simpa using integral_wrt_weighted_measure h fun _ => (1 : ℝ)
  rw [gamma_function_integral_formula, key, integral_wrt_weighted_measure h, integral_wrt_weighted_measure h, iterate_three_eq_compose, integral_sub, integral_add, integral_sub,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [smul_eq_mul]; ring
  all_goals exact continuous_on_integrable h (Continuous.continuousOn (by fun_prop))
include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).integral_quadratic_expression m = (const (p := p) l).integral_quadratic_expression m')
include e
theorem tail_measure_difference_formula {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have hp : (1 : ℝ) < p := p_is_greater_than_one
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have h2 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (p : ℝ) ≠ 0 := by positivity
  have := wt_is_finite_measure h; have := wt_is_finite_measure h'
  have d : ∀ l ∈ Icc 1 (p : ℝ), ∫ a, max (a - l) 0 ∂wt m - ∫ a, max (a - l) 0 ∂wt m' =
      (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)) * l ^ 2 +
      -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)) * l +
      p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1)) := by
    intro l hl
    have hc := Real.coe_toNNReal l (zero_le_one.trans hl.1)
    have E := e l.toNNReal (Real.toNNReal_pos.2 (by linarith [hl.1]))
    rw [const_functional_expansion h (by rwa [hc]), const_functional_expansion h' (by rwa [hc]), hc] at E
    linear_combination (norm := skip) (-1 / (2 * ((p : ℝ) + 1) * (p - 1))) * E
    field_simp; ring
  have s := fun {b} hb => measure_difference_tail_formula (continuous_on_integrable (wt_vanishes_outside_interval h) continuousOn_id)
    (continuous_on_integrable (wt_vanishes_outside_interval h') continuousOn_id) d (b := b) hb
  have hP := s ⟨hp, le_rfl⟩
  rw [measure_vanishes_on_upper_ray (wt_vanishes_outside_interval h) le_rfl, measure_vanishes_on_upper_ray (wt_vanishes_outside_interval h') le_rfl] at hP
  rcases hb.1.eq_or_lt with rfl | hb1
  · rw [measure_tail_full_below_one (wt_vanishes_outside_interval h) le_rfl, measure_tail_full_below_one (wt_vanishes_outside_interval h') le_rfl]
    linear_combination (norm := skip) (-((p : ℝ) - 1) / p) * hP
    field_simp; ring
  · linear_combination (norm := skip) s ⟨hb1, hb.2⟩ - hP
    field_simp; ring
theorem measure_equality_from_mass_inequality (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have hp : (1 : ℝ) < p := p_is_greater_than_one
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have := wt_is_finite_measure h; have := wt_is_finite_measure h'
  have c0 : 0 ≤ (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by linarith)
  have E := measure_decomposition_on_interval (by linarith) (wt_vanishes_outside_interval h) (wt_vanishes_outside_interval h') _ fun b hb => by
    rw [Real.coe_toNNReal _ c0]; exact tail_measure_difference_formula h h' e hb
  have M := congrArg (fun κ => ∫ a, a⁻¹ ∂κ) E
  rw [integral_inverse_under_weighted h, integral_add_measure (continuous_on_integrable (wt_vanishes_outside_interval h') inverse_continuous_on_Icc)
    ((inverse_continuous_on_Icc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).smul_measure_nnreal,
    integral_inverse_under_weighted h', integral_smul_nnreal_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp.le, integral_inv_of_pos one_pos (by linarith), div_one,
    NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul] at M
  have L := Real.lt_log_one_add_of_pos (sub_pos.2 hp)
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at L
  have hD : (m.real univ - m'.real univ) * (Real.log p * (p - 1 + 2) - 2 * (p - 1)) = 0 := by
    linear_combination (norm := skip) (-2 * ((p : ℝ) - 1)) * M
    field_simp; ring
  have hD : m.real univ = m'.real univ := by rcases mul_eq_zero.1 hD with h0 | h0 <;> linarith
  rw [hD, sub_self, mul_zero, zero_div, Real.toNNReal_zero, zero_smul, add_zero] at E
  rw [← wt_with_inverse_density_is_m h, E, wt_with_inverse_density_is_m h']
theorem measure_equality_on_Ico_support : m = m' :=
  (le_total _ _).elim (measure_equality_from_mass_inequality h h' e) fun hle =>
    (measure_equality_from_mass_inequality h' h (fun l hl => (e l hl).symm) hle).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
