module

public import Proofs.bounded_measurable_valuations
public import Proofs.geometric_exponent_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem p_gt_one_approximation_error_and_difference_quotients : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem round_up_at_zero (μ : ℝ) : ceil_power_scale p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem round_up_formula (ht : 0 < t) (μ : ℝ) : ceil_power_scale p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem round_up_bounds (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ < p * t :=
  round_up_formula (p := p) ht μ ▸ geometric_sequence_bounds.mem_3 p_gt_one_approximation_error_and_difference_quotients ht hμ
theorem round_up_characterization (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    ceil_power_scale p t μ = μ * (p : ℝ) ^ n := by
  rw [round_up_formula ht, geometric_sequence_bounds.unique_2 p_gt_one_approximation_error_and_difference_quotients hμ (geometric_sequence_bounds.mem_3 p_gt_one_approximation_error_and_difference_quotients ht hμ) ⟨h₁, h₂⟩]
theorem round_up_unit_interval (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : ceil_power_scale p t μ = μ := by
  simpa using round_up_characterization (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem round_up_scale_invariance (hμ : 0 < μ) (ht : 0 ≤ t) : ceil_power_scale p t (p * μ) = ceil_power_scale p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [round_up_at_zero, round_up_at_zero]
  have hp : (0 : ℝ) < p := one_pos.trans p_gt_one_approximation_error_and_difference_quotients
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := geometric_sequence_bounds.mem_3 (p_gt_one_approximation_error_and_difference_quotients (p := p)) ht hμ
  rw [round_up_formula ht μ, ← e]
  exact round_up_characterization ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem round_up_locally_constant (ht : 0 < t) (hμ : 0 < μ) (h : ceil_power_scale p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, ceil_power_scale p s μ = ceil_power_scale p t μ := by
  have hw := round_up_bounds (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, ceil_power_scale p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [round_up_formula ht] at h₁ h₂ ⊢
  exact round_up_characterization hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_composition_with_approx {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => ceil_power_scale p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def approx_error (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - ceil_power_scale p t μ|
omit [Fact p.Prime] in
theorem approx_error_nonneg : 0 ≤ approx_error p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem approx_error_sq_eq : approx_error p t μ ^ 2 = ((p + 1) * t / 2 - ceil_power_scale p t μ) ^ 2 := sq_abs _
theorem approx_error_bound_tighter (ht : 0 ≤ t) (hμ : 0 < μ) : approx_error p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [approx_error, round_up_at_zero]
  have hw := round_up_bounds (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem approx_error_bound_approximation_error_and_difference_quotients (ht : 0 ≤ t) (hμ : 0 < μ) : approx_error p t μ ≤ (p + 1) / 2 * t :=
  (approx_error_bound_tighter ht hμ).trans (by linarith)
theorem approx_error_minimality (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : approx_error p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((approx_error_bound_approximation_error_and_difference_quotients le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := approx_error_bound_tighter (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [approx_error, round_up_characterization ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem approx_error_lipschitz_one_sided (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    approx_error p t μ ≤ approx_error p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [approx_error_bound_approximation_error_and_difference_quotients (p := p) ht hμ, approx_error_nonneg (p := p) (t := 0) (μ := μ)]
  refine (approx_error_minimality ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← round_up_formula hs, approx_error, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem approx_error_lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |approx_error p t μ - approx_error p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := approx_error_lipschitz_one_sided (p := p) hs ht hμ
  have h₂ := approx_error_lipschitz_one_sided (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem approx_error_sq_lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |approx_error p t μ ^ 2 - approx_error p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : approx_error p t μ + approx_error p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [approx_error_bound_approximation_error_and_difference_quotients (p := p) ht hμ, approx_error_bound_approximation_error_and_difference_quotients (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg approx_error_nonneg approx_error_nonneg)]
  refine (mul_le_mul h (approx_error_lipschitz hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem approx_error_scaling (hμ : 0 < μ) : approx_error p t μ = μ * approx_error p (t / μ) 1 := by
  have h : ceil_power_scale p t μ = μ * ceil_power_scale p (t / μ) 1 := by
    simp only [ceil_power_scale, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [approx_error, approx_error, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem approx_error_continuous_on (ht : 0 ≤ t) : ContinuousOn (approx_error p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => approx_error p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using approx_error_lipschitz (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => approx_error_scaling hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem gamma_integral_formula (γ : bounded_measurable_function (p := p)) : γ.main_integral m = ∫ μ, 2 * approx_error p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [main_integral, approx_error_sq_eq]
include h
omit [Fact p.Prime] in
theorem bounded_on_implies_integrable {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem squared_error_integrable (γ : bounded_measurable_function (p := p)) : Integrable (fun μ => 2 * approx_error p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (bounded_on_implies_integrable h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_composition_with_approx hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ approx_error_nonneg ((approx_error_bound_approximation_error_and_difference_quotients (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
