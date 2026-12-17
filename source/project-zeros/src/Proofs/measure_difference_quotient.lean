module

public import Proofs.ceil_power_scale_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function
variable {p : ℕ} [Fact p.Prime]

theorem level_set_subset_p_power_multiples {l : ℝ} (hl : 0 < l) :
    {μ | ceil_power_scale p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : ceil_power_scale p l μ = l)
  rw [ceil_power_scale_positive_time_formula hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans p_is_greater_than_one).ne')]

theorem non_level_set_countable (m : Measure ℝ) [IsFiniteMeasure m] :
    {l : ℝ≥0 | ¬nonneg_measure_condition p m l}.Countable := by
  have hS := Measure.countable_meas_level_set_pos (μ := m) measurable_id
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ =>
    hS.preimage (f := fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) fun a b h =>
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans p_is_greater_than_one).ne') h)))
    |>.mono fun l hl => ?_
  rcases eq_or_ne l 0 with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn => hl ⟨pos_iff_ne_zero.2 h0,
    measure_mono_null (level_set_subset_p_power_multiples (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)))
      (measure_iUnion_null fun n => by simpa using hn n)⟩))

def second_difference_quotient (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * approx_error p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * approx_error p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * approx_error p l μ ^ 2)) / ε

theorem tendsto_remainder_term_to_zero {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ)
    (h : ceil_power_scale p l μ ≠ l) :
    Tendsto (fun ε => second_difference_quotient p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have Z_satisfies_relation : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, ceil_power_scale p (f ε) μ = ceil_power_scale p l μ := fun f hf h0 => by
    have := (NNReal.continuous_coe.comp hf).tendsto 0
    rw [Function.comp_apply, h0] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually
      (round_down_locally_constant (NNReal.coe_pos.2 hl) hμ h)
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 => ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  have bound_monotone_exponent : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ceil_power_scale p (l + ε * g : ℝ≥0) μ = ceil_power_scale p l μ :=
    Z_satisfies_relation _ (by fun_prop) (by simp)
  have hdn : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ceil_power_scale p (l - ε * g : ℝ≥0) μ = ceil_power_scale p l μ :=
    Z_satisfies_relation _ (by fun_prop) (by simp)
  filter_upwards [bound_monotone_exponent, hdn, hs, self_mem_nhdsWithin] with ε bound_monotone_exponent hdn hs hε
  simp only [second_difference_quotient, approx_error_sq_eq]
  rw [bound_monotone_exponent, hdn, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 (show 0 < ε from hε)).ne']
  ring

theorem remainder_term_bound (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) :
    |second_difference_quotient p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hg' : (ε : ℝ) * g ≤ ε * C :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |approx_error p t μ ^ 2 - approx_error p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε :=
    fun t h₁ h₂ => (approximation_error_squared_lipschitz l.coe_nonneg t.coe_nonneg hμ).trans <| by
      calc _ ≤ ((p + 1) / 2 : ℝ) ^ 2 * ((2 * l + C) * (ε * C)) := by gcongr
        _ = _ := by ring
  have bound_monotone_exponent := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [second_difference_quotient, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at bound_monotone_exponent hdn ⊢
  constructor <;> linarith [bound_monotone_exponent.1, bound_monotone_exponent.2, hdn.1, hdn.2]

theorem derivative_tendsto_zero_measure (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : nonneg_measure_condition p m l) (γ : bounded_measurable_function (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).integral_quadratic_expression m +
      ((const l).sub_bounded_measurable_valuations (γ.smul ε)).integral_quadratic_expression m - 2 * (const (p := p) l).integral_quadratic_expression m) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hint (ε : ℝ≥0) : Integrable (fun μ => second_difference_quotient p l (γ.1 μ) ε μ) m :=
    (((gamma_integrand_integrable h ((const l).add (γ.smul ε))).add
      (gamma_integrand_integrable h ((const l).sub_bounded_measurable_valuations (γ.smul ε)))).sub
        ((gamma_integrand_integrable h (const l)).const_mul 2)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := m)
    (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => second_difference_quotient p l (γ.1 μ) ε μ) (f := fun _ => 0)
    (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (hint ε).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε =>
      (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ =>
        remainder_term_bound l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬ceil_power_scale p l μ ≠ l} = 0),
        (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h)] with μ hk hμ
      exact tendsto_remainder_term_to_zero hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε => ?_
  have h_sq_error_intbl := gamma_integrand_integrable h ((const l).add (γ.smul ε))
  have jacobi_identity_triple := gamma_integrand_integrable h ((const l).sub_bounded_measurable_valuations (γ.smul ε))
  have i₀ := gamma_integrand_integrable h (const (p := p) l)
  simp only [second_difference_quotient]
  rw [integral_div, integral_sub, integral_add]
  all_goals first | exact h_sq_error_intbl | exact jacobi_identity_triple | exact i₀.const_mul 2 | exact h_sq_error_intbl.add jacobi_identity_triple |
    (simp only [gamma_function_integral_formula, integral_const_mul]; rfl)

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
