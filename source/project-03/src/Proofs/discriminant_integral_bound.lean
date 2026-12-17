import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

theorem integrable_negative_power_ball (c : ℂ) {p : ℝ} (r : ℝ) (hp : p < 2) :
    Integrable ((Metric.ball c r).indicator fun z : ℂ => ‖z - c‖ ^ (-p)) := by
  have h0 : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-p)) (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := p) (by simp) (by simpa using hp)
      (Filter.Eventually.of_forall fun z => ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hm := measurePreserving_sub_right (volume : Measure ℂ) c
  have he : MeasurableEmbedding (fun z : ℂ => z - c) :=
    (MeasurableEquiv.subRight c).measurableEmbedding
  have h1 := (hm.integrableOn_comp_preimage he).2 h0
  have hs : (fun z : ℂ => z - c) ⁻¹' Metric.ball 0 r = Metric.ball c r := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  rw [hs] at h1
  exact h1.integrable_indicator measurableSet_ball

theorem integrable_norm_power_times_linear {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    Integrable (fun z : ℂ => ‖z‖ ^ (-s) * ‖4 * z + 1‖⁻¹) := by
  have hA := integrable_negative_power_ball 0 (1 / 8) h2
  have hB := integrable_negative_power_ball (-(1 / 4)) (1 / 8) (p := 1) (by norm_num)
  have hC := integrable_one_add_norm (E := ℂ) (μ := volume) (r := s + 1)
    (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  refine (((hA.const_mul 2).add (hB.const_mul ((8 : ℝ) ^ s))).add
    (hC.const_mul (3 * 9 ^ s))).mono'
    ((measurable_norm.pow_const _).mul
      (measurable_norm.comp (by fun_prop)).inv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hs0 : (0 : ℝ) < s := by linarith
  set a := ‖z‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hq : ‖4 * z + 1‖ = 4 * ‖z - -(1 / 4)‖ := by
    rw [show 4 * z + 1 = 4 * (z - -(1 / 4)) by ring, norm_mul]; norm_num
  have hI1 : 0 ≤ (Metric.ball (0 : ℂ) (1 / 8)).indicator (fun z : ℂ => ‖z - 0‖ ^ (-s)) z :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hI2 : 0 ≤ (Metric.ball (-(1 / 4) : ℂ) (1 / 8)).indicator
      (fun z : ℂ => ‖z - -(1 / 4)‖ ^ (-(1 : ℝ))) z :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have I_cubed_eq_neg_I : 0 ≤ (1 + a) ^ (-(s + 1)) := Real.rpow_nonneg (by positivity) _
  have h_sub_ne_zero : (0 : ℝ) ≤ 9 ^ s := by positivity
  have z_sub_x_ne_zero : (0 : ℝ) ≤ 8 ^ s := by positivity
  have hK0 : 0 ≤ a ^ (-s) := Real.rpow_nonneg ha0 _
  rw [Real.norm_of_nonneg (mul_nonneg hK0 (inv_nonneg.2 (norm_nonneg _)))]
  simp only [Pi.add_apply]
  by_cases norm_nonneg_z : a < 1 / 8
  · have hm : z ∈ Metric.ball (0 : ℂ) (1 / 8) := by simpa [ha] using norm_nonneg_z
    rw [Set.indicator_of_mem hm]
    simp only [sub_zero]
    have hb : 1 / 2 ≤ ‖4 * z + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(4 * z))
      simp only [norm_neg, norm_mul, norm_one, sub_neg_eq_add] at this
      rw [add_comm] at this
      norm_num at this ⊢
      linarith
    have : ‖4 * z + 1‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left this hK0
    rw [← ha]
    nlinarith [mul_nonneg z_sub_x_ne_zero hI2, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h_sub_ne_zero) I_cubed_eq_neg_I]
  rw [not_lt] at norm_nonneg_z
  have h_a_pos : 0 < a := by linarith
  have house_pow_le_pow_house : a ^ (-s) ≤ (1 / 8) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) norm_nonneg_z (by linarith)
  have h_m_bound_2 : ((1 : ℝ) / 8) ^ (-s) = 8 ^ s := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  by_cases coordinate_satisfies_H : ‖z - -(1 / 4)‖ < 1 / 8
  · have hm : z ∈ Metric.ball (-(1 / 4) : ℂ) (1 / 8) := by simpa [dist_eq_norm] using coordinate_satisfies_H
    rw [Set.indicator_of_mem hm]
    rcases (norm_nonneg (z - -(1 / 4))).eq_or_lt with h0 | hc
    · rw [hq, ← h0]
      simp only [mul_zero, inv_zero]
      nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hI1, mul_nonneg z_sub_x_ne_zero hI2,
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h_sub_ne_zero) I_cubed_eq_neg_I]
    rw [hq, Real.rpow_neg_one]
    have e1 : (4 * ‖z - -(1 / 4)‖)⁻¹ ≤ ‖z - -(1 / 4)‖⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hc]; linarith
    have := mul_le_mul house_pow_le_pow_house e1 (by positivity) (by positivity)
    rw [h_m_bound_2] at this
    rw [← ha]
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hI1,
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h_sub_ne_zero) I_cubed_eq_neg_I]
  rw [not_lt] at coordinate_satisfies_H
  have hc : 1 + a ≤ 12 * ‖z - -(1 / 4)‖ := by
    have := norm_sub_le (z - -(1 / 4)) (-(1 / 4))
    simp only [sub_neg_eq_add] at this
    have h4 : ‖(-(1 / 4) : ℂ)‖ = 1 / 4 := by norm_num
    have : a ≤ ‖z - -(1 / 4)‖ + 1 / 4 := by
      rw [ha]; calc ‖z‖ = ‖(z - -(1 / 4)) + (-(1 / 4))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ = _ := by rw [h4]
    linarith
  have e1 : a ^ (-s) ≤ 9 ^ s * (1 + a) ^ (-s) := by
    have : a ^ (-s) ≤ ((1 + a) / 9) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9),
      div_inv_eq_mul, mul_comm] at this
    exact this
  have e2 : ‖4 * z + 1‖⁻¹ ≤ 3 * (1 + a) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, hq, inv_le_comm₀ (by positivity) (by positivity), mul_inv,
      inv_inv]
    nlinarith
  have eval_rename_sum_inr_eq_aeval_map : (1 + a) ^ (-(s + 1)) = (1 + a) ^ (-s) * (1 + a) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have := mul_le_mul e1 e2 (by positivity) (by positivity)
  rw [← ha]
  rw [eval_rename_sum_inr_eq_aeval_map]
  nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hI1, mul_nonneg z_sub_x_ne_zero hI2]

theorem integrable_outside_half_plane :
    Integrable ({w : ℂ | 1 / 2 < ‖w‖}.indicator fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹) := by
  have hB := integrable_negative_power_ball (-1) (1 / 2) (p := 1) (by norm_num)
  have hC := integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
    (by rw [Complex.finrank_real_complex]; norm_num)
  have hmeas : MeasurableSet {w : ℂ | 1 / 2 < ‖w‖} :=
    measurableSet_lt measurable_const measurable_norm
  refine ((hB.const_mul 4).add (hC.const_mul 45)).mono'
    ((((measurable_norm.pow_const 2).inv).mul
      (measurable_norm.comp (by fun_prop)).inv).indicator hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply]
  have hI2 : 0 ≤ (Metric.ball (-1 : ℂ) (1 / 2)).indicator
      (fun z : ℂ => ‖z - -1‖ ^ (-(1 : ℝ))) w :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have I_cubed_eq_neg_I : 0 ≤ (1 + ‖w‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  by_cases hw : w ∈ {w : ℂ | 1 / 2 < ‖w‖}
  swap
  · rw [Set.indicator_of_notMem hw, norm_zero]; nlinarith
  rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (by positivity)]
  have hw' : 1 / 2 < ‖w‖ := hw
  have hwp : 0 < ‖w‖ := by linarith
  have e1 : (‖w‖ ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  by_cases coordinate_satisfies_H : ‖w - -1‖ < 1 / 2
  · have hm : w ∈ Metric.ball (-1 : ℂ) (1 / 2) := by simpa [dist_eq_norm] using coordinate_satisfies_H
    rw [Set.indicator_of_mem hm, Real.rpow_neg_one, sub_neg_eq_add]
    have := mul_le_mul_of_nonneg_right e1 (inv_nonneg.2 (norm_nonneg (w + 1)))
    nlinarith
  rw [not_lt, sub_neg_eq_add] at coordinate_satisfies_H
  have hc : 1 + ‖w‖ ≤ 5 * ‖w + 1‖ := by
    have : ‖w‖ ≤ ‖w + 1‖ + 1 := by
      calc ‖w‖ = ‖(w + 1) + (-1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ = _ := by simp
    linarith
  have eval_rename_sum_inr_eq_aeval_map : (1 + ‖w‖) ^ (-(3 : ℝ)) = ((1 + ‖w‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [eval_rename_sum_inr_eq_aeval_map]
  have hp : 0 < ‖w‖ ^ 2 * ‖w + 1‖ := by
    have : 0 < ‖w + 1‖ := by linarith
    positivity
  have h3 : (1 + ‖w‖) ^ 2 ≤ (3 * ‖w‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 := mul_le_mul h3 hc (by positivity) (by positivity)
  have key : (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹ ≤ 45 * ((1 + ‖w‖) ^ 3)⁻¹ := by
    calc (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹ = 1 / (‖w‖ ^ 2 * ‖w + 1‖) := by rw [one_div, mul_inv]
      _ ≤ 45 / (1 + ‖w‖) ^ 3 := by
        rw [div_le_div_iff₀ hp (by positivity)]; nlinarith
      _ = 45 * ((1 + ‖w‖) ^ 3)⁻¹ := by rw [div_eq_mul_inv]
  nlinarith

theorem pointwise_bound_triple_product {δ T : ℝ} (h_delta_nonneg_2 : 0 < δ) (hT : 1 ≤ T) (z : ℂ)
    (hz : z ≠ 0) (hz' : 4 * z + 1 ≠ 0) (h_trace_eq_2 : z + 4 * (T : ℂ) ≠ 0) :
    (‖z‖ * ‖4 * z + 1‖ * ‖z + 4 * (T : ℂ)‖)⁻¹ ≤
      (2 * T) ^ (δ - 1) * (‖z‖ ^ (-(1 + δ)) * ‖4 * z + 1‖⁻¹) +
      (128 * T ^ 3)⁻¹ * {w : ℂ | 1 / 2 < ‖w‖}.indicator
        (fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹) ((4 * T)⁻¹ • z) := by
  have valuation_subring_integral_2 : 0 < T := by linarith
  have hI : 0 ≤ {w : ℂ | 1 / 2 < ‖w‖}.indicator (fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹)
      ((4 * T)⁻¹ • z) :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have norm_eq_self : ‖(4 * (T : ℂ))‖ = 4 * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg valuation_subring_integral_2.le]; norm_num
  have aeval_homogeneous_scaling_span_integrality_transcendence : (4 * T)⁻¹ • z + 1 = (4 * T)⁻¹ • (z + 4 * (T : ℂ)) := by
    rw [smul_add, Complex.real_smul, Complex.real_smul]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast valuation_subring_integral_2.ne'
    push_cast
    field_simp
  have hn1 : ‖(4 * T)⁻¹ • z‖ = ‖z‖ / (4 * T) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hn2 : ‖(4 * T)⁻¹ • z + 1‖ = ‖z + 4 * (T : ℂ)‖ / (4 * T) := by
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hb1 : 4 * ‖z‖ - 1 ≤ ‖4 * z + 1‖ := by
    have := norm_sub_norm_le (4 * z) (-1)
    rw [norm_neg, sub_neg_eq_add, norm_mul] at this
    norm_num at this
    linarith
  have h_case : 4 * T - ‖z‖ ≤ ‖z + 4 * (T : ℂ)‖ := by
    have := norm_sub_norm_le (4 * (T : ℂ)) (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm, norm_eq_self] at this
    linarith
  set a := ‖z‖ with ha
  set b := ‖4 * z + 1‖ with hb
  set c := ‖z + 4 * (T : ℂ)‖ with hc
  have ha0 : 0 < a := norm_pos_iff.2 hz
  have corollary_Q : 0 < b := norm_pos_iff.2 hz'
  have hc0 : 0 < c := norm_pos_iff.2 h_trace_eq_2
  by_cases hza : a ≤ 2 * T
  · have e1 : c⁻¹ ≤ (2 * T) ^ (δ - 1) * a ^ (-δ) := by
      have h1 : (2 * T) ^ (-δ) ≤ a ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos ha0 hza (by linarith)
      have h2 : (2 * T) ^ (δ - 1) * (2 * T) ^ (-δ) = (2 * T)⁻¹ := by
        rw [← Real.rpow_add (by positivity), show δ - 1 + -δ = -1 by ring, Real.rpow_neg_one]
      have h3 : c⁻¹ ≤ (2 * T)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 2 * T)
        (δ - 1))
      linarith
    calc (a * b * c)⁻¹ = (a⁻¹ * b⁻¹) * c⁻¹ := by rw [mul_inv, mul_inv]
      _ ≤ (a⁻¹ * b⁻¹) * ((2 * T) ^ (δ - 1) * a ^ (-δ)) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = (2 * T) ^ (δ - 1) * (a ^ (-(1 + δ)) * b⁻¹) := by
        rw [neg_add, Real.rpow_add ha0, Real.rpow_neg_one]; ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) hI)
  rw [not_le] at hza
  have hw : (4 * T)⁻¹ • z ∈ {w : ℂ | 1 / 2 < ‖w‖} := by
    show 1 / 2 < ‖(4 * T)⁻¹ • z‖
    rw [hn1, lt_div_iff₀ (by positivity)]; linarith
  rw [Set.indicator_of_mem hw, hn1, hn2]
  have hb2 : 2 * a ≤ b := by linarith
  have e : (128 * T ^ 3)⁻¹ * (((a / (4 * T)) ^ 2)⁻¹ * (c / (4 * T))⁻¹) = (2 * a ^ 2 * c)⁻¹ := by
    field_simp; ring
  rw [e]
  have h5 : (a * b * c)⁻¹ ≤ (2 * a ^ 2 * c)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hb2 (mul_pos ha0 hc0).le])
  have reduction_coordinate_height_dichotomy : 0 ≤ (2 * T) ^ (δ - 1) * (a ^ (-(1 + δ)) * b⁻¹) := by positivity
  linarith

theorem discriminant_integral_growth_bound_neron_group_law_main_theorems_3 : discriminant_integral_growth_bound_neron_group_law_main_theorems_2 := by
  intro ε hε
  set δ := min ε (1 / 2) with hδ
  have h_delta_nonneg_2 : 0 < δ := lt_min hε (by norm_num)
  have h_delta_bound_5 : δ ≤ ε := min_le_left _ _
  have h_delta_witness : δ ≤ 1 / 2 := min_le_right _ _
  have hK := integrable_norm_power_times_linear (s := 1 + δ) (by linarith) (by linarith)
  have hL := integrable_outside_half_plane
  set A := ∫ z : ℂ, ‖z‖ ^ (-(1 + δ)) * ‖4 * z + 1‖⁻¹ with hA
  set B := ∫ w : ℂ, {w : ℂ | 1 / 2 < ‖w‖}.indicator
    (fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹) w with hB
  have h_poly_coeff_nonneg : 0 ≤ A := integral_nonneg fun z => by positivity
  have hB0 : 0 ≤ B :=
    integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨A + B + 1, by linarith, fun t ht => ?_⟩
  obtain ⟨T, h_tendsto_2⟩ : ∃ T : ℝ, T = t := ⟨_, rfl⟩
  have hT : (1 : ℝ) ≤ T := by rw [h_tendsto_2]; exact_mod_cast ht
  have valuation_subring_integral_2 : (0 : ℝ) < T := by linarith
  have h_decomposition := hL.comp_smul (inv_ne_zero (by positivity : (4 * T) ≠ 0))
  set F : ℂ → ℝ := fun z => (2 * T) ^ (δ - 1) * (‖z‖ ^ (-(1 + δ)) * ‖4 * z + 1‖⁻¹) +
      (128 * T ^ 3)⁻¹ * {w : ℂ | 1 / 2 < ‖w‖}.indicator
        (fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹) ((4 * T)⁻¹ • z) with hF
  have hFi : Integrable F := (hK.const_mul _).add (h_decomposition.const_mul _)
  have hF0 : ∀ z : ℂ, 0 ≤ F z := fun z =>
    add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _))
  have hint : ∫ z, F z = (2 * T) ^ (δ - 1) * A + (128 * T ^ 3)⁻¹ * ((4 * T) ^ 2 * B) := by
    rw [hF, integral_add (hK.const_mul _) (h_decomposition.const_mul _), integral_const_mul,
      integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume) _ (by positivity : (0 : ℝ) ≤ 4 * T),
      Complex.finrank_real_complex, smul_eq_mul]
  have hct : ((T : ℝ) : ℂ) = (t : ℂ) := by rw [h_tendsto_2, Complex.ofReal_natCast]
  have existence_special_eigenvector : ∀ᵐ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * (t : ℂ))‖₊ : ℝ≥0∞)⁻¹ ≤
      ENNReal.ofReal (F z) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)),
      compl_mem_ae_iff.2 (measure_singleton (-(1 / 4) : ℂ)),
      compl_mem_ae_iff.2 (measure_singleton (-(4 * (T : ℂ))))] with z h1 h2 h3
    have hz : z ≠ 0 := h1
    have hz' : 4 * z + 1 ≠ 0 := fun h =>
      h2 (Set.mem_singleton_iff.2 (by linear_combination h / 4))
    have h_trace_eq_2 : z + 4 * (T : ℂ) ≠ 0 := fun h =>
      h3 (Set.mem_singleton_iff.2 (by linear_combination h))
    rw [← hct]
    have hp : 0 < ‖z * (4 * z + 1) * (z + 4 * (T : ℂ))‖ :=
      norm_pos_iff.2 (mul_ne_zero (mul_ne_zero hz hz') h_trace_eq_2)
    rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul]
    exact pointwise_bound_triple_product h_delta_nonneg_2 hT z hz hz' h_trace_eq_2
  have hfin : (2 * T) ^ (δ - 1) * A + (128 * T ^ 3)⁻¹ * ((4 * T) ^ 2 * B) ≤
      (A + B + 1) * (t : ℝ) ^ (ε - 1) := by
    rw [← h_tendsto_2]
    have hp : 0 ≤ T ^ (ε - 1) := Real.rpow_nonneg valuation_subring_integral_2.le _
    have h1 : (2 * T) ^ (δ - 1) ≤ T ^ (ε - 1) := by
      rw [Real.mul_rpow (by norm_num) valuation_subring_integral_2.le]
      have := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : δ - 1 ≤ 0)
      have h' : T ^ (δ - 1) ≤ T ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      have h'' : 0 ≤ T ^ (δ - 1) := Real.rpow_nonneg valuation_subring_integral_2.le _
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (δ - 1)]
    have h2 : (128 * T ^ 3)⁻¹ * (4 * T) ^ 2 ≤ T ^ (ε - 1) := by
      have e : (128 * T ^ 3)⁻¹ * (4 * T) ^ 2 = (8 * T)⁻¹ := by field_simp; ring
      have h' : T ^ (-1 : ℝ) ≤ T ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      rw [Real.rpow_neg_one] at h'
      rw [e]
      exact le_trans (inv_anti₀ valuation_subring_integral_2 (by linarith)) h'
    have := mul_le_mul_of_nonneg_right h1 h_poly_coeff_nonneg
    have := mul_le_mul_of_nonneg_right h2 hB0
    nlinarith
  calc curve_discriminant_integral t ≤ ∫⁻ z, ENNReal.ofReal (F z) := lintegral_mono_ae existence_special_eigenvector
    _ = ENNReal.ofReal (∫ z, F z) :=
      (ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hint]; exact hfin)

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
