module

public import Proofs.bounded_measurable_valuations
import Proofs.geometric_exponent_bounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function
variable {p : ℕ}

theorem indicator_measurable_bdd_above_bounded_measurable_valuations_2 (γ : bounded_measurable_function (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : bounded_measurable_function (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : bounded_measurable_function (p := p) := ⟨_, indicator_measurable_bdd_above_bounded_measurable_valuations_2 γ hA⟩
theorem to_nnreal_measurable_bdd : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def to_nnreal_instance : bounded_measurable_function (p := p) := ⟨_, to_nnreal_measurable_bdd⟩
def mk_word (γ : bounded_measurable_function (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem scaling_level_set_measurable (γ : bounded_measurable_function (p := p)) (n : ℤ) : MeasurableSet (γ.mk_word n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem p_gt_one_approximation_error_and_difference_quotients : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem floor_padic_strict_bounds (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ < p * t := by
  rw [ceil_power_scale, ite_eq_right ht.ne']
  exact geometric_sequence_bounds.mem_2 p_gt_one_approximation_error_and_difference_quotients ht hμ
theorem floor_padic_nonneg_bounds (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [ceil_power_scale]
  · exact ⟨(floor_padic_strict_bounds ht hμ).1, (floor_padic_strict_bounds ht hμ).2.le⟩
theorem round_up_characterization (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    ceil_power_scale p t μ = μ * (p : ℝ) ^ n := by
  rw [ceil_power_scale, ite_eq_right ht.ne', geometric_sequence_bounds.unique_2 p_gt_one_approximation_error_and_difference_quotients hμ (geometric_sequence_bounds.mem_2 p_gt_one_approximation_error_and_difference_quotients ht hμ) h]
theorem floor_padic_idempotent (ht : 0 < t) (hμ : 0 < μ) : ceil_power_scale p (ceil_power_scale p t μ) μ = ceil_power_scale p t μ := by
  have h := ht.trans_le (floor_padic_strict_bounds (p := p) ht hμ).1
  rw [ceil_power_scale, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [ceil_power_scale]
  rw [ite_eq_right ht.ne']
  exact round_up_characterization h hμ ⟨le_rfl, lt_mul_of_one_lt_left h p_gt_one_approximation_error_and_difference_quotients⟩
theorem floor_padic_nearby_values {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    ceil_power_scale p t' μ = ceil_power_scale p t μ ∨ ceil_power_scale p t' μ = p * ceil_power_scale p t μ := by
  have hp := p_gt_one_approximation_error_and_difference_quotients (p := p)
  obtain ⟨h₁, h₂⟩ := floor_padic_strict_bounds (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ceil_power_scale p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (round_up_characterization (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((round_up_characterization (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : bounded_measurable_function (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem first_component_eq_scaled_valuation : (γ.ceil_power_op.1 μ : ℝ) = ceil_power_scale p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (floor_padic_nonneg_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem gamma_first_le_first : γ.1 μ ≤ γ.ceil_power_op.1 μ := by
  rw [← NNReal.coe_le_coe, γ.first_component_eq_scaled_valuation hμ]
  exact (floor_padic_nonneg_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem first_le_p_times_gamma_first : γ.ceil_power_op.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.first_component_eq_scaled_valuation hμ]
  exact (floor_padic_nonneg_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem first_is_zero_or_power_of_p : γ.ceil_power_op.1 μ = 0 ∨ ∃ n : ℤ, γ.ceil_power_op.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.first_component_eq_scaled_valuation hμ, ceil_power_scale]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem first_eq_max_expression_bounded_measurable_valuations_2 : (γ.op_a.1 μ : ℝ) = max (ceil_power_scale p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.first_component_eq_scaled_valuation hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem first_eq_max_expression_bounded_measurable_valuations_3 : (γ.op_b.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) 0 := by
  rw [← γ.first_component_eq_scaled_valuation hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem minus_eq_difference : (γ.op_b.1 μ - γ.op_a.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ := by
  rw [γ.first_eq_max_expression_bounded_measurable_valuations_3 hμ, γ.first_eq_max_expression_bounded_measurable_valuations_2 hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem times_eq_zero (μ : ℝ) : γ.op_b.1 μ * γ.op_a.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.ceil_power_op.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem sum_squared_eq_difference_squared : (γ.op_a.1 μ + γ.op_b.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.op_b.1 μ * γ.op_a.1 μ : ℝ) = 0 := by exact_mod_cast γ.times_eq_zero μ
  rw [← γ.minus_eq_difference hμ]
  linarith
theorem linear_combination_of_decomposition_components : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.op_a.1 μ = 2 * γ.ceil_power_op.1 μ + 2 * γ.op_b.1 μ := by
  have h := γ.minus_eq_difference hμ
  rw [← γ.first_component_eq_scaled_valuation hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem two_le_p_plus_two_bounded_measurable_valuations_2 (μ : ℝ) : 2 * γ.op_a.1 μ ≤ ((p : ℝ≥0) + 2) * γ.ceil_power_op.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem two_le_p_plus_two_bounded_measurable_valuations_3 : 2 * γ.op_b.1 μ ≤ ((p : ℝ≥0) + 2) * γ.ceil_power_op.1 μ :=
  calc 2 * γ.op_b.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.gamma_first_le_first hμ)

end entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function
