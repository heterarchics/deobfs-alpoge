module

public import Proofs.ceil_power_scale

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function
variable {p : ℕ} [Fact p.Prime]

theorem fixed_point_set_subset_powers {l : ℝ} (hl : 0 < l) : {μ | ceil_power_scale p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := fun μ hμ => by
  have hp : (p : ℝ) ≠ 0 := (one_pos.trans p_gt_one_approximation_error_and_difference_quotients).ne'
  rw [mem_ofPred, round_up_formula hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rw [mem_singleton_iff, zpow_neg, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hp), hμ]

theorem countable_bad_exponents (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬nonneg_measure_condition p m l}.Countable := by
  have hp : (p : ℝ) ≠ 0 := (one_pos.trans p_gt_one_approximation_error_and_difference_quotients).ne'
  have hA : {x : ℝ | 0 < m {y | id y = x}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have hn : ∀ n : ℤ, ((fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) ⁻¹' {x : ℝ | 0 < m {y | id y = x}}).Countable :=
    fun n => hA.preimage fun l l' e => NNReal.eq (mul_right_cancel₀ (zpow_ne_zero n hp) e)
  refine ((countable_singleton 0).union (countable_iUnion hn)).mono fun l hl => ?_
  by_contra hc
  simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_preimage, mem_ofPred, not_or, not_exists, not_lt,
    nonpos_iff_eq_zero] at hc
  have hl₀ : 0 < l := pos_iff_ne_zero.2 hc.1
  exact hl ⟨hl₀, measure_mono_null (fixed_point_set_subset_powers hl₀) (measure_iUnion_null hc.2)⟩

def difference_quotient_expr (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * approx_error p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * approx_error p (l - ε * g : ℝ≥0) μ ^ 2 - 2 * (2 * approx_error p l μ ^ 2)) / ε

theorem difference_quotient_tends_to_zero {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (h : ceil_power_scale p l μ ≠ l) :
    Tendsto (fun ε => difference_quotient_expr p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have hc := round_up_locally_constant (p := p) (NNReal.coe_pos.2 hl) hμ h
  have t₀ : Tendsto (fun ε : ℝ≥0 => ε * g) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (zero_mul g)
  have t₁ : Tendsto (fun ε : ℝ≥0 => ((l + ε * g : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂ : Tendsto (fun ε : ℝ≥0 => ((l - ε * g : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₃ : Tendsto (fun ε : ℝ≥0 => ((p + 1) * g : ℝ) ^ 2 * ε) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (t₃.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (t₁.eventually hc), nhdsWithin_le_nhds (t₂.eventually hc),
    nhdsWithin_le_nhds (t₀.eventually (gt_mem_nhds hl))] with ε hε h₁ h₂ h₃
  have hε' : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 hε).ne'
  rw [difference_quotient_expr, approx_error_sq_eq, approx_error_sq_eq, approx_error_sq_eq, h₁, h₂, NNReal.coe_sub h₃.le]
  push_cast
  field_simp
  ring

theorem difference_quotient_bound_approximation_error_and_difference_quotients (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1) {μ : ℝ} (hμ : 0 < μ) :
    |difference_quotient_expr p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have h_eps_mul_le : ε * g ≤ ε * C := mul_le_mul_right hg ε
  have hC : ε * g ≤ C := (mul_le_of_le_one_left zero_le hε₁).trans hg
  have key : ∀ t : ℝ≥0, t ≤ l + ε * g → l ≤ t + ε * g →
      |approx_error p t μ ^ 2 - approx_error p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε := fun t h₁ h₂ => by
    have h₁' : (t : ℝ) ≤ l + ε * g := by exact_mod_cast h₁
    have h₂' : (l : ℝ) ≤ t + ε * g := by exact_mod_cast h₂
    have h₃ : (ε : ℝ) * g ≤ ε * C := by exact_mod_cast h_eps_mul_le
    have h₄ : (ε : ℝ) * g ≤ C := by exact_mod_cast hC
    refine (approx_error_sq_lipschitz l.coe_nonneg t.coe_nonneg hμ).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      (by positivity)) (by positivity)
  have h₁ := abs_le.1 (key (l + ε * g) le_rfl (le_self_add.trans le_self_add))
  have h₂ := abs_le.1 (key (l - ε * g) (tsub_le_self.trans le_self_add) le_tsub_add)
  rw [difference_quotient_expr, abs_div, NNReal.abs_eq, div_le_iff₀ (NNReal.coe_pos.2 hε)]
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

theorem derivative_of_integral_ratio_vanishes (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : nonneg_measure_condition p m l) (γ : bounded_measurable_function (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).main_integral m + ((const l).sub_bounded_measurable_valuations (γ.smul ε)).main_integral m -
      2 * (const (p := p) l).main_integral m) / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hae : ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p := h
  have is_step_fn_2 : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * approx_error p (l + ε * γ.1 μ : ℝ≥0) μ ^ 2) m :=
    fun ε => squared_error_integrable h ((const l).add (γ.smul ε))
  have h_integrable_sq_error : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * approx_error p (l - ε * γ.1 μ : ℝ≥0) μ ^ 2) m :=
    fun ε => squared_error_integrable h ((const l).sub_bounded_measurable_valuations (γ.smul ε))
  have int : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * approx_error p (l + ε * γ.1 μ : ℝ≥0) μ ^ 2 +
      2 * approx_error p (l - ε * γ.1 μ : ℝ≥0) μ ^ 2) m := fun ε => (is_step_fn_2 ε).add (h_integrable_sq_error ε)
  have is_step_fn_filtration : Integrable (fun μ => 2 * (2 * approx_error p l μ ^ 2)) m := (squared_error_integrable h (const l)).const_mul 2
  have e : ∀ ε : ℝ≥0, (((const l).add (γ.smul ε)).main_integral m + ((const l).sub_bounded_measurable_valuations (γ.smul ε)).main_integral m -
      2 * (const (p := p) l).main_integral m) / ε = ∫ μ, difference_quotient_expr p l (γ.1 μ) ε μ ∂m := fun ε => by
    simp only [difference_quotient_expr]
    rw [integral_div, integral_sub (int ε) is_step_fn_filtration, integral_add (is_step_fn_2 ε) (h_integrable_sq_error ε), integral_const_mul 2 fun μ =>
      2 * approx_error p l μ ^ 2, gamma_integral_formula, gamma_integral_formula, gamma_integral_formula]
    rfl
  simp only [e]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => difference_quotient_expr p l (γ.1 μ) ε μ) (f := fun _ => 0) (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (((int ε).sub is_step_fn_filtration).div_const (ε : ℝ)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · simpa only [integral_zero] using lim
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact hae.mono fun μ hμ => difference_quotient_bound_approximation_error_and_difference_quotients l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2 (one_pos.trans_le hμ.1)
  · filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ kernel_nonzero_3
    exact difference_quotient_tends_to_zero hl.1 _ (one_pos.trans_le hμ.1) kernel_nonzero_3

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
