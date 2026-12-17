module

public import Proofs.bounded_measurable_functions
public import Proofs.geometric_rounding_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem p_is_greater_than_one : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem ceil_power_scale_at_zero_is_zero (μ : ℝ) : ceil_power_scale p 0 μ = 0 := by simp [ceil_power_scale]
omit [Fact p.Prime] in
theorem ceil_power_scale_positive_time_formula (ht : 0 < t) (μ : ℝ) :
    ceil_power_scale p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [ceil_power_scale, ht.ne']
theorem ceil_step_bounds (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ < p * t := by
  rw [ceil_power_scale_positive_time_formula ht]; exact geometric_sequence_bounds.lift_zero_mem p_is_greater_than_one ht hμ
theorem round_eq_power (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : ceil_power_scale p t μ = μ * (p : ℝ) ^ n := by
  rw [ceil_power_scale_positive_time_formula ht, geometric_sequence_bounds.lift_ae_eq_implies_eq p_is_greater_than_one hμ (geometric_sequence_bounds.lift_zero_mem p_is_greater_than_one ht hμ) ⟨h₁, h₂⟩]
theorem round_down_at_base (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : ceil_power_scale p t μ = μ := by
  simpa using round_eq_power (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem round_down_scale_by_p (hμ : 0 < μ) (ht : 0 ≤ t) : ceil_power_scale p t (p * μ) = ceil_power_scale p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [ceil_power_scale]
  have hp : (0 : ℝ) < p := one_pos.trans p_is_greater_than_one
  have h := ceil_step_bounds ht (mul_pos hp hμ) (p := p)
  rw [ceil_power_scale_positive_time_formula ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (round_eq_power ht hμ h.1 h.2).symm
theorem round_down_locally_constant (ht : 0 < t) (hμ : 0 < μ) (h : ceil_power_scale p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, ceil_power_scale p s μ = ceil_power_scale p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans p_is_greater_than_one
  obtain ⟨h₁, h₂⟩ := ceil_step_bounds ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [ceil_power_scale_positive_time_formula ht] at hs this ⊢
  exact round_eq_power h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem round_down_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => ceil_power_scale p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def approx_error (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - ceil_power_scale p t μ|
omit [Fact p.Prime] in
theorem approx_error_nonneg : 0 ≤ approx_error p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem approx_error_sq_eq : approx_error p t μ ^ 2 = ((p + 1) * t / 2 - ceil_power_scale p t μ) ^ 2 := sq_abs _
theorem approximation_error_bound_approximation_error_and_difference_quotients (ht : 0 ≤ t) (hμ : 0 < μ) : approx_error p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [approx_error, ceil_power_scale]
  obtain ⟨h₁, h₂⟩ := ceil_step_bounds ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem approx_error_bound_approximation_error_and_difference_quotients (ht : 0 ≤ t) (hμ : 0 < μ) : approx_error p t μ ≤ (p + 1) / 2 * t :=
  (approximation_error_bound_approximation_error_and_difference_quotients ht hμ).trans (by linarith)
theorem approximation_error_power_bound (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    approx_error p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [approx_error, ceil_power_scale]; positivity
  have hp := p_is_greater_than_one (p := p)
  obtain ⟨h₁, h₂⟩ := ceil_step_bounds ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := geometric_sequence_bounds.geometric_monotone_bound hp hμ h
    rw [← ceil_power_scale_positive_time_formula ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [approx_error, ceil_power_scale_positive_time_formula ht]
  · have h₃ := geometric_sequence_bounds.geometric_monotone_bound hp hμ h
    rw [← ceil_power_scale_positive_time_formula ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem approximation_error_triangle_ineq (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    approx_error p t μ ≤ approx_error p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, approx_error, ceil_power_scale] using approx_error_bound_approximation_error_and_difference_quotients ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - ceil_power_scale p s μ) ((p + 1) * s / 2 - ceil_power_scale p s μ)
  rw [show (p + 1) * t / 2 - ceil_power_scale p s μ - ((p + 1) * s / 2 - ceil_power_scale p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := approximation_error_power_bound ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← ceil_power_scale_positive_time_formula hs] at this
  unfold approx_error at *
  linarith
theorem approximation_error_lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |approx_error p t μ - approx_error p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [approximation_error_triangle_ineq hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [approximation_error_triangle_ineq ht hs hμ (p := p)]⟩
theorem approximation_error_squared_lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |approx_error p t μ ^ 2 - approx_error p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (approx_error_bound_approximation_error_and_difference_quotients ht hμ (p := p)) (approx_error_bound_approximation_error_and_difference_quotients hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg approx_error_nonneg approx_error_nonneg)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (approximation_error_lipschitz hs ht hμ) (abs_nonneg _)
          ((add_nonneg approx_error_nonneg approx_error_nonneg).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem approximation_error_homogeneity (hμ : 0 < μ) : approx_error p t μ = μ * approx_error p (t / μ) 1 := by
  have : (p + 1) * t / 2 - ceil_power_scale p t μ = μ * ((p + 1) * (t / μ) / 2 - ceil_power_scale p (t / μ) 1) := by
    simp only [ceil_power_scale, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [approx_error, approx_error, this, abs_mul, abs_of_pos hμ]
theorem approximation_error_continuous (ht : 0 ≤ t) : ContinuousOn (approx_error p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (approx_error p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v boolean_component_weight => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact approximation_error_lipschitz boolean_component_weight hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => approximation_error_homogeneity hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem gamma_function_integral_formula (γ : bounded_measurable_function (p := p)) : γ.integral_quadratic_expression m = ∫ μ, 2 * approx_error p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [bounded_measurable_function.integral_quadratic_expression, approx_error_sq_eq]
include h
omit [Fact p.Prime] in
theorem bounded_measurable_integrable_approximation_error_and_difference_quotients {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem gamma_integrand_integrable (γ : bounded_measurable_function (p := p)) :
    Integrable (fun μ => 2 * approx_error p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine bounded_measurable_integrable_approximation_error_and_difference_quotients h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (round_down_measurable hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (approx_error_bound_approximation_error_and_difference_quotients (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [approx_error_nonneg, this]
end Integral
end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
