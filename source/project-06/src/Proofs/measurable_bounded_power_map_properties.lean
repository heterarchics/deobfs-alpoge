module

public import Proofs.measure_uniqueness_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime]

private theorem p_gt_one_approximation_error_and_difference_quotients : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] in
theorem measurable_power_map (c : ℝ) : Measurable (scaled_log_quotient p c) := by
  have log : Measurable fun μ : ℝ => Real.logb p (c * μ) :=
    (Real.measurable_log.comp (measurable_const_mul c)).div_const _
  exact (measurable_const_mul c).div ((measurable_of_countable fun k : ℤ => (p : ℝ) ^ k).comp log.floor)

theorem power_map_in_Ico {c μ : ℝ} (h : 0 < c * μ) : scaled_log_quotient p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp := p_gt_one_approximation_error_and_difference_quotients (p := p)
  have pos : (0 : ℝ) < p := one_pos.trans hp
  rw [scaled_log_quotient, Set.mem_Ico, one_le_div (zpow_pos pos _), div_lt_iff₀ (zpow_pos pos _), ← zpow_one_add₀ pos.ne',
    ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp h, ← Real.logb_lt_iff_lt_rpow hp h]
  exact ⟨Int.floor_le _, by push_cast; linarith [Int.lt_floor_add_one (Real.logb p (c * μ))]⟩

theorem power_map_integer_exponent_identity (n : ℕ) {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : scaled_log_quotient p ((p : ℝ) ^ n) μ = μ := by
  have hp := p_gt_one_approximation_error_and_difference_quotients (p := p)
  have pos : (0 : ℝ) < p := one_pos.trans hp
  have hμ : 0 < μ := one_pos.trans_le h.1
  have floor : ⌊Real.logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [Real.logb_mul (pow_pos pos n).ne' hμ.ne', Real.logb_pow, Real.logb_self_eq_one hp, mul_one,
      Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ⟨Real.logb_nonneg hp h.1, ?_⟩, add_zero]
    rw [Real.logb_lt_iff_lt_rpow hp hμ, Real.rpow_one]
    exact h.2
  rw [scaled_log_quotient, floor, zpow_natCast, mul_div_cancel_left₀ _ (pow_pos pos n).ne']

theorem measurable_bdd_above_condition.scaled_log_quotient {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) {c : ℝ} (hc : 0 < c) : measurable_bdd_above_condition p (γ ∘ scaled_log_quotient p c) :=
  ⟨h.1.comp (measurable_power_map c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, power_map_in_Ico (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩)⟩

omit [Fact p.Prime] in
theorem measurable_bdd_above_condition.bounded_by_exists_sup {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ h_kernel_cond μ hμ => h_kernel_cond ⟨μ, hμ, rfl⟩

omit [Fact p.Prime] in
theorem measurable_bdd_above_condition.X_memLp_two {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, h_kernel_cond⟩ := h.bounded_by_exists_sup
  refine MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using h_kernel_cond μ hμ

omit [Fact p.Prime] in
theorem simple_func_satisfies_property (f : SimpleFunc ℝ ℝ≥0) : measurable_bdd_above_condition p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩

omit [Fact p.Prime] in
theorem measurable_bdd_above_condition.approximate_by_simple_funcs_L2 {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn γ h.1 Set.univ 0 (Set.mem_univ _)
  have lim : Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 (∫ _, (0 : ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun μ => (γ μ : ℝ) ^ 2) (fun n => ?_)
      (h.X_memLp_two hm).integrable_sq (fun n => .of_forall fun μ => ?_) (.of_forall fun μ => ?_)
    · exact (((f n).measurable.coe_nnreal_real.sub h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · have := SimpleFunc.edist_approxOn_le h.1 (Set.mem_univ 0) μ n
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, NNReal.dist_eq, NNReal.dist_eq,
        NNReal.coe_zero, zero_sub, abs_neg] at this
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 this
    · have := NNReal.tendsto_coe.2 (SimpleFunc.tendsto_approxOn h.1 (Set.mem_univ 0) (x := μ) (by simp))
      simpa using (this.sub_const (γ μ : ℝ)).pow 2
  exact ⟨f, by simpa using lim⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
