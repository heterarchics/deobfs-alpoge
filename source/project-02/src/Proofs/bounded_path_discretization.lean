module

public import Proofs.valuation_step_function_energy
public import Proofs.shift_measure_integrability
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

namespace step_function_bounded_support_probabilistic_independence_bounds
variable {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ}

theorem step_eq_top_beyond_bound (h : step_function_bounded_support_probabilistic_independence_bounds x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem shift_by_real (h : step_function_bounded_support_probabilistic_independence_bounds x R) (hR : R ≤ R') : step_function_bounded_support_probabilistic_independence_bounds x R' :=
  ⟨h.step_eq_top_beyond_bound (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem nonneg_order_subring (h : step_function_bounded_support_probabilistic_independence_bounds x R) (hm : top_val L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [top_val, h₁, valued_complete_lattice.val_bot] at hm
  exact zero_ne_one hm

theorem is_unit_dilation (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_function_bounded_support_probabilistic_independence_bounds (x.is_unit_dilation A) A :=
  ⟨by simp [restrict_step_eq_ite], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [restrict_step_eq_ite, this, ha.not_ge]⟩

theorem concat_bounded_by_sum (hx : step_function_bounded_support_probabilistic_independence_bounds x R) (hy : step_function_bounded_support_probabilistic_independence_bounds y R) : step_function_bounded_support_probabilistic_independence_bounds (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [add_step, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.step_eq_top_beyond_bound (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [add_step, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem le_add_delta_ceil_div {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.step_round_le_step {δ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (x.is_unit_modulation δ 0 hδ).step a ≤ x.step a := x.anti (le_add_delta_ceil_div hδ a)

theorem is_unit_modulation (h : step_function_bounded_support_probabilistic_independence_bounds x R) {δ : ℝ} (hδ : 0 < δ) : step_function_bounded_support_probabilistic_independence_bounds (x.is_unit_modulation δ 0 hδ) (R + δ) := by
  refine ⟨h.step_eq_top_beyond_bound ?_, fun a ha => le_bot_iff.1 ((step_round_le_step hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem round_step_finite_range (h : step_function_bounded_support_probabilistic_independence_bounds x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.is_unit_modulation δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [ceil_shift_step_eq]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.step_eq_top_beyond_bound (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem meet_sum_expansion (h : step_function_bounded_support_probabilistic_independence_bounds x R) (hR : 0 ≤ R) (S : L) :
    inner_product_form x (is_unit_of_is_unit_submodule S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [integration_by_parts_step hR h.1 h.2, mass_of_L_eq_val, pairing_of_L_eq_inf_val]
  ring

end step_function_bounded_support_probabilistic_independence_bounds

variable {L : Type*} [valued_complete_lattice L]

theorem meet_step_interval_integrable (x : step_function_structure_entropy_decomposition_determinant L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_right S (x.anti h))

theorem step_interval_integrable (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => valued_lattice.val_monotone_modular_lattice_metric_2 (x.anti h)

theorem concat_step_monotone {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [add_step, add_step]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_difference_le_dist {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hm : top_val L = 1) (hR : 0 ≤ R) (hx : step_function_bounded_support_probabilistic_independence_bounds x R)
    (hy : step_function_bounded_support_probabilistic_independence_bounds y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := bregman_one_sided_lipschitz (is_unit_of_is_unit_submodule (⊤ : L)) y x
  have hn : norm_from_origin (is_unit_of_is_unit_submodule (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) zero_le_one, norm_sq_of_L_eq_val, one_pow, ← hm, top_val]
  rw [hn, one_mul, dist_symm_normed_cone_structure _ y, dist_symm_normed_cone_structure _ x, hx.meet_sum_expansion hR, hy.meet_sum_expansion hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (step_interval_integrable y _ _) (step_interval_integrable x _ _)]
  linarith

theorem truncation_tendsto_self (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => x.is_unit_dilation n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.C_measure_equals) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.C_measure_equals)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (identity_memLp2 x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← clamp_operator_dist_sq, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem functional_continuous_probabilistic_independence_bounds {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : X) : Continuous (inner_product_form x) := by
  unfold inner_product_form norm_from_origin
  fun_prop

private theorem step_truncation_eq_step (x : step_function_structure_entropy_decomposition_determinant L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.is_unit_dilation A).step a = x.step a := by
  rw [abs_lt] at h
  rw [restrict_step_eq_ite, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_step_meet_eq_linear (y : step_function_structure_entropy_decomposition_determinant L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem step_val_mul_le_energy (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : a * val (x.step a) ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x := by
  refine ge_of_tendsto (((functional_continuous_probabilistic_independence_bounds _).tendsto x).comp (truncation_tendsto_self x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.is_unit_dilation n
  have hy : step_function_bounded_support_probabilistic_independence_bounds y n := step_function_bounded_support_probabilistic_independence_bounds.is_unit_dilation n x
  have e : x.step a = y.step a := (step_truncation_eq_step x (by simpa using hn)).symm
  have h₁ := integral_step_meet_eq_linear y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => padic_val_nonneg_from_norm_bound _
  rw [Function.comp, dist_symm_normed_cone_structure, e, hy.meet_sum_expansion n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (meet_step_interval_integrable y _ _ a) (meet_step_interval_integrable y _ a _)]
  linarith

theorem energy_difference_bound (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    inner_product_form (is_unit_of_is_unit_submodule ⊤) x - inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x ≤ a * (top_val L - val (x.step a)) := by
  refine le_of_tendsto ((((functional_continuous_probabilistic_independence_bounds _).sub (functional_continuous_probabilistic_independence_bounds _)).tendsto x).comp (truncation_tendsto_self x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.is_unit_dilation n
  have hy : step_function_bounded_support_probabilistic_independence_bounds y n := step_function_bounded_support_probabilistic_independence_bounds.is_unit_dilation n x
  have e : x.step a = y.step a := (step_truncation_eq_step x (by simpa using hn)).symm
  have h₁ := integral_step_meet_eq_linear y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * top_val L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (meet_step_interval_integrable y ⊤ _ _)
      (intervalIntegrable_const (c := top_val L)) fun _ _ => val_le_top _
  rw [Function.comp, Pi.sub_apply, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure _ y, e, hy.meet_sum_expansion n.cast_nonneg, hy.meet_sum_expansion n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (meet_step_interval_integrable y ⊤ _ a) (meet_step_interval_integrable y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (meet_step_interval_integrable y (y.step a) _ a) (meet_step_interval_integrable y (y.step a) a _)]
  change _ - n * top_val L - _ ≤ _
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
