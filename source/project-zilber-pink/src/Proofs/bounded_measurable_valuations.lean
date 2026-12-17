module

public import Proofs.bounded_measurable_functions
import Proofs.geometric_rounding_bounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function
variable {p : ℕ}

theorem indicator_measurable_bdd_above_bounded_measurable_valuations_3 (γ : bounded_measurable_function (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : bounded_measurable_function (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : bounded_measurable_function (p := p) := ⟨_, indicator_measurable_bdd_above_bounded_measurable_valuations_3 γ hA⟩
theorem toNNReal_measurable_bdd_above : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

protected def identity_is_polynomial_growth : bounded_measurable_function (p := p) := ⟨_, toNNReal_measurable_bdd_above⟩
def zmod_char_group_homomorphism (γ : bounded_measurable_function (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem scaling_level_set_measurable (γ : bounded_measurable_function (p := p)) (n : ℤ) : MeasurableSet (γ.zmod_char_group_homomorphism n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem p_is_greater_than_one : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem round_strict_bounds (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ < p * t := by
  rw [ceil_power_scale, ite_eq_right ht.ne']
  exact geometric_sequence_bounds.lift_zero_mem p_is_greater_than_one ht hμ

theorem round_nonstrict_bounds (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ ceil_power_scale p t μ ∧ ceil_power_scale p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [ceil_power_scale]
  · exact (round_strict_bounds ht hμ).imp_right le_of_lt

theorem round_eq_power (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    ceil_power_scale p t μ = μ * (p : ℝ) ^ n := by
  rw [ceil_power_scale, ite_eq_right ht.ne', geometric_sequence_bounds.lift_ae_eq_implies_eq p_is_greater_than_one hμ (geometric_sequence_bounds.lift_zero_mem p_is_greater_than_one ht hμ) h]

theorem round_idempotent_bounded_measurable_valuations (ht : 0 < t) (hμ : 0 < μ) : ceil_power_scale p (ceil_power_scale p t μ) μ = ceil_power_scale p t μ := by
  have hc := ht.trans_le (round_strict_bounds (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, ceil_power_scale p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact round_eq_power hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc p_is_greater_than_one⟩

theorem round_nearby_values {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    ceil_power_scale p t' μ = ceil_power_scale p t μ ∨ ceil_power_scale p t' μ = p * ceil_power_scale p t μ := by
  have hw := round_strict_bounds (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (p_is_greater_than_one (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, ceil_power_scale p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (round_eq_power (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((round_eq_power (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : bounded_measurable_function (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem round_gamma_bounds : (γ.1 μ : ℝ) ≤ ceil_power_scale p (γ.1 μ) μ ∧ ceil_power_scale p (γ.1 μ) μ ≤ p * γ.1 μ :=
  round_nonstrict_bounds (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem gamma_round_eq : (γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ : ℝ) = ceil_power_scale p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (round_gamma_bounds γ hμ).1)

theorem gamma_le_ceil_power_op : γ.1 μ ≤ γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ :=
  NNReal.coe_le_coe.1 ((round_gamma_bounds γ hμ).1.trans_eq (gamma_round_eq γ hμ).symm)

theorem val_le_p_mul_val : γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [gamma_round_eq γ hμ] using (round_gamma_bounds γ hμ).2

theorem val_zero_or_p_power : γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ = 0 ∨ ∃ n : ℤ, γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ = μ * (p : ℝ) ^ n := by
  have e := gamma_round_eq γ hμ
  unfold ceil_power_scale at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem val_eq_max_expr_bounded_measurable_valuations_2 : (γ.op_a.1 μ : ℝ) = max (ceil_power_scale p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, gamma_round_eq γ hμ]
  congr 1; push_cast; ring

theorem val_eq_max_expr_bounded_measurable_valuations_3 : (γ.op_b.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, gamma_round_eq γ hμ]
  congr 1; push_cast; ring

theorem diff_eq_expr : (γ.op_b.1 μ - γ.op_a.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ := by
  rw [val_eq_max_expr_bounded_measurable_valuations_3 γ hμ, val_eq_max_expr_bounded_measurable_valuations_2 γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem product_zero_bounded_measurable_valuations (μ : ℝ) : γ.op_b.1 μ * γ.op_a.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem sum_sq_eq_expr_sq :
    (γ.op_a.1 μ + γ.op_b.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.op_b.1 μ * γ.op_a.1 μ : ℝ) = 0 := by exact_mod_cast product_zero_bounded_measurable_valuations γ μ
  rw [← diff_eq_expr γ hμ]
  linear_combination 4 * h

theorem rho_decomposition_unique : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.op_a.1 μ = 2 * γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ + 2 * γ.op_b.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [diff_eq_expr γ hμ, gamma_round_eq γ hμ]

omit hμ in
theorem two_le_p_plus_two_bounded_measurable_valuations_4 (μ : ℝ) : 2 * γ.op_a.1 μ ≤ ((p : ℝ≥0) + 2) * γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem two_le_p_plus_two_bounded_measurable_valuations_5 : 2 * γ.op_b.1 μ ≤ ((p : ℝ≥0) + 2) * γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [val_eq_max_expr_bounded_measurable_valuations_3 γ hμ, gamma_round_eq γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (round_gamma_bounds γ hμ).1
  split_ifs <;> nlinarith [(round_gamma_bounds γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function
