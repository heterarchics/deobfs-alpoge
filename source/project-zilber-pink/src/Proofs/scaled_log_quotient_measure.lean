module

public import Proofs.probabilistic_independence_2

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

def compose_power_map (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace embedding_homomorphism_construction

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem p_is_greater_than_one : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem power_map_measurable (c : ℝ) : Measurable (compose_power_map p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem log_fractional_part_formula (h : 0 < c * μ) :
    Real.log (compose_power_map p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [compose_power_map, Real.log_div h.ne' (zpow_pos (by linarith [p_is_greater_than_one (p := p)]) _).ne',
    Real.log_zpow]

theorem power_map_range (h : 0 < c * μ) : compose_power_map p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := p_is_greater_than_one
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [compose_power_map, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [compose_power_map, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem fractional_part_preserves_Ico (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    compose_power_map p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact power_map_range (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem composition_preserves_admissibility {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (hc : 0 < c) :
    measurable_bdd_above_on_Ico p (γ ∘ compose_power_map p c) := by
  exact ⟨h.1.comp (power_map_measurable c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, fractional_part_preserves_Ico hc hμ, rfl⟩)⟩

theorem pushforward_complement_zero {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (compose_power_map p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (power_map_measurable c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h_mu_plus_i_ne_zero => hμ (fractional_part_preserves_Ico hc h_mu_plus_i_ne_zero)) h

theorem product_gamma_integrable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, h_kernel_cond⟩, ⟨bound_3, le_2⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * bound_3) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using h_kernel_cond ⟨μ, hμ, rfl⟩) (by simpa using le_2 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end embedding_homomorphism_construction

end entropy_decomposition_determinant.probabilistic_independence_bounds
