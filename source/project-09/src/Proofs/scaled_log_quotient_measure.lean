module

public import Proofs.probabilistic_independence_bounds_3

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

def scaled_log_quotient (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace embedding_homomorphism_construction
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem p_gt_one_approximation_error_and_difference_quotients : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_power_map (c : ℝ) : Measurable (scaled_log_quotient p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem scaled_log_quotient_log_identity (h : 0 < c * μ) :
    Real.log (scaled_log_quotient p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := p_gt_one_approximation_error_and_difference_quotients (p := p)
  rw [scaled_log_quotient, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem power_map_in_Ico (h : 0 < c * μ) : scaled_log_quotient p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := p_gt_one_approximation_error_and_difference_quotients (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem scaled_log_quotient_preserves_Ico (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : scaled_log_quotient p c μ ∈ Set.Ico (1 : ℝ) p :=
  power_map_in_Ico (mul_pos hc (one_pos.trans_le h.1))

theorem scaled_log_quotient_preserves_property {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (hc : 0 < c) : measurable_bdd_above_condition p (γ ∘ scaled_log_quotient p c) :=
  ⟨h.1.comp (measurable_power_map c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, scaled_log_quotient_preserves_Ico hc hμ, rfl⟩)⟩

theorem measure_zero_complement_map {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (scaled_log_quotient p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_power_map c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (scaled_log_quotient_preserves_Ico hc h')) h

theorem linear_gaussian_integrable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨lp_element_measurable, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp lp_element_measurable).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end embedding_homomorphism_construction
end entropy_decomposition_determinant.probabilistic_independence_bounds
