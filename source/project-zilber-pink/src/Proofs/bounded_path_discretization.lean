module

public import Proofs.step_function_energy
public import Proofs.joint_measure_shifts
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

namespace step_function_threshold_probabilistic_independence_bounds
variable {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ}

theorem step_above_radius_is_top (h : step_function_threshold_probabilistic_independence_bounds x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem shift_error_bound (h : step_function_threshold_probabilistic_independence_bounds x R) (hR : R ≤ R') : step_function_threshold_probabilistic_independence_bounds x R' :=
  ⟨h.step_above_radius_is_top (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem s_nonneg (h : step_function_threshold_probabilistic_independence_bounds x R) (hm : lift_sum_formula L = 1) : 0 ≤ R := by
  by_contra! hR
  have : lift_sum_formula L = 0 := by rw [lift_sum_formula, ← h.1, h.2 (-R) (by linarith), valued_complete_lattice.val_bot]
  linarith

theorem is_rat_trunc (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_threshold_probabilistic_independence_bounds (x.is_rat_trunc A) A := by
  refine ⟨by simp [restrict_step_eq_ite], fun a ha => ?_⟩
  simp [restrict_step_eq_ite, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem add_bounded_doubles_radius (hx : step_function_threshold_probabilistic_independence_bounds x R) (hy : step_function_threshold_probabilistic_independence_bounds y R) : step_function_threshold_probabilistic_independence_bounds (x ⊞₂ y) (2 * R) := by
  simp only [step_function_threshold_probabilistic_independence_bounds, sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, sum_decomposition_sum_elim]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.step_above_radius_is_top (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem ceil_lower_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem ceil_strict_upper_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.step_approx_le_step {δ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (x.quantize_step δ 0 hδ).step a ≤ x.step a :=
  x.anti (ceil_lower_bound hδ a)

theorem quantize_step (h : step_function_threshold_probabilistic_independence_bounds x R) {δ : ℝ} (hδ : 0 < δ) : step_function_threshold_probabilistic_independence_bounds (x.quantize_step δ 0 hδ) (R + δ) := by
  simp only [step_function_threshold_probabilistic_independence_bounds, ceil_shift_step_eq]
  exact ⟨h.step_above_radius_is_top (by linarith [ceil_strict_upper_bound hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [ceil_lower_bound hδ a])⟩

theorem step_approx_finite_range (h : step_function_threshold_probabilistic_independence_bounds x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.quantize_step δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [ceil_shift_step_eq]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.step_above_radius_is_top h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem meet_val_sum_identity (h : step_function_threshold_probabilistic_independence_bounds x R) (hR : 0 ≤ R) (S : L) :
    fin_sum_inclusion x (lift_equiv S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [step_integral_formula_orthogonal_pair_lattice_steps_2 hR h.1 h.2, step_mean_eq_val]
  simp only [pairing_of_L_eq_inf_val]
  ring

end step_function_threshold_probabilistic_independence_bounds

variable {L : Type*} [valued_complete_lattice L]

theorem interval_integrable_meet (x : step_function_structure_entropy_decomposition_determinant L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => valued_lattice.val_monotone_modular_lattice_metric_4 (inf_le_inf_right S (x.anti h))

theorem interval_integrable_step (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => valued_lattice.val_monotone_modular_lattice_metric_4 (x.anti h)

theorem add_monotone_step {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, sum_decomposition_sum_elim]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem integral_diff_le_dist {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hm : lift_sum_formula L = 1) (hR : 0 ≤ R)
    (hx : step_function_threshold_probabilistic_independence_bounds x R) (hy : step_function_threshold_probabilistic_independence_bounds y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : p_adic_norm_formula (lift_equiv (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ p_adic_norm_formula (lift_equiv (⊤ : L))), (step_second_moment_eq_val (⊤ : L)).trans hm]
  have key := inner_lipschitz_in_second_arg (lift_equiv (⊤ : L)) y x
  rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric _ x, hy.meet_val_sum_identity hR, hx.meet_val_sum_identity hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (interval_integrable_step y _ _)
    (interval_integrable_step x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem scale_tendsto_identity (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => x.is_rat_trunc n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.is_rat_trunc n) ^ 2) atTop (𝓝 0) := by
    simp only [soft_threshold_distance_squared, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (identity_memLp_two x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem continuous_probabilistic_independence_bounds {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : X) : Continuous (fin_sum_inclusion x) := by
  unfold normed_smul_metric_space.fin_sum_inclusion normed_smul_metric_space.p_adic_norm_formula
  fun_prop

private theorem principal_ideal_integral_formula (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    fin_sum_inclusion (lift_equiv (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.measure_m_equals_opaque_constant := by
  rw [pairing_step_integral_formula, joint_measure_diagonal, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem step_value_scaled_upper_bound (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    a * val (x.step a) ≤ fin_sum_inclusion (lift_equiv (x.step a)) x := by
  rw [principal_ideal_integral_formula, ← real_icI_eq_val_step, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((identity_memLp_two x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem step_top_minus_stepped_difference_bound (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    fin_sum_inclusion (lift_equiv ⊤) x - fin_sum_inclusion (lift_equiv (x.step a)) x ≤ a * (lift_sum_formula L - val (x.step a)) := by
  have hi := (identity_memLp_two x).integrable one_le_two
  rw [step_top_eq_const_one, pairing_const_left, one_mul, step_mean, principal_ideal_integral_formula,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← real_iio_eq_total_minus_step, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end entropy_decomposition_determinant.probabilistic_independence_bounds
