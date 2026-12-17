module
public import Proofs.bump_function_sums
public import Proofs.clamped_ramp_bounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace step_function_integral_and_exponential_bounds

theorem level_set_characterization_of_monotone_antitone_step_function {F : ℤ → ℝ} {lo b c hi : ℤ} (hbc : b < c) (h_eval_product : c ≤ hi)
    (h_zero_below_lo : ∀ t, t < lo → F t = 0) (h_f_zero_above_hi : ∀ t, hi ≤ t → F t = 0) (h1 : ∀ t, b ≤ t → t < c → F t = 1)
    (hmono : MonotoneOn F (Set.Iic (c - 1))) (hanti : AntitoneOn F (Set.Ici b)) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ∃ p q : ℤ, lo ≤ p ∧ p ≤ b ∧ c ≤ q ∧ q ≤ hi ∧ ∀ t, (y ≤ F t ↔ p ≤ t ∧ t < q) := by
  classical
  have h_norm_bound_9 : y ≤ F b := by rw [h1 b le_rfl hbc]; exact hy1
  have h_f_lt_y : F hi < y := by rw [h_f_zero_above_hi hi le_rfl]; exact hy
  obtain ⟨p, hp, h_above_cond⟩ := Int.exists_least_of_bdd (P := fun z => y ≤ F z)
    ⟨lo, fun z hz => by
      by_contra hh
      push Not at hh
      have := h_zero_below_lo z hh
      linarith⟩ ⟨b, h_norm_bound_9⟩
  obtain ⟨q, hq, aeval_eq_zero_x⟩ := Int.exists_least_of_bdd (P := fun z => b ≤ z ∧ F z < y)
    ⟨b, fun z hz => hz.1⟩ ⟨hi, by omega, h_f_lt_y⟩
  have hpb : p ≤ b := h_above_cond b h_norm_bound_9
  have h_lo_le_p_2 : lo ≤ p := by
    by_contra hh
    push Not at hh
    have := h_zero_below_lo p hh
    linarith
  have cq_ne_zero : c ≤ q := by
    by_contra hh
    push Not at hh
    have := h1 q hq.1 hh
    linarith [hq.2]
  have h_interp_bound_2 : q ≤ hi := aeval_eq_zero_x hi ⟨by omega, h_f_lt_y⟩
  refine ⟨p, q, h_lo_le_p_2, hpb, cq_ne_zero, h_interp_bound_2, fun t => ⟨fun ht => ⟨h_above_cond t ht, ?_⟩, fun ht => ?_⟩⟩
  · by_contra hh
    push Not at hh
    have := hanti (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 (le_trans hq.1 hh)) hh
    linarith [hq.2]
  · by_cases product_valuation_bound_relation_valuation_construction : t ≤ b
    · have := hmono (Set.mem_Iic.2 (by omega : p ≤ c - 1)) (Set.mem_Iic.2 (by omega : t ≤ c - 1)) ht.1
      linarith
    · push Not at product_valuation_bound_relation_valuation_construction
      by_contra hh
      push Not at hh
      have := aeval_eq_zero_x t ⟨product_valuation_bound_relation_valuation_construction.le, hh⟩
      omega

theorem exp_ceil_log_sandwich {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have hu0 : 0 < u := lt_of_lt_of_le hβ hu
  have hx : 0 ≤ Real.log (u / β) / η :=
    div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le
  have h1 := Nat.le_ceil (Real.log (u / β) / η)
  have h2 := Nat.ceil_lt_add_one hx
  set i := ⌈Real.log (u / β) / η⌉₊
  have e1 : Real.log (u / β) ≤ i * η := by rwa [div_le_iff₀ hη] at h1
  have e2 : (i : ℝ) * η < Real.log (u / β) + η := by
    have := mul_lt_mul_of_pos_right h2 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  constructor
  · have := Real.exp_le_exp.2 e1
    rw [Real.exp_log (div_pos hu0 hβ), div_le_iff₀ hβ] at this
    linarith
  · have := Real.exp_lt_exp.2 e2
    rw [Real.exp_add, Real.exp_log (div_pos hu0 hβ)] at this
    calc β * Real.exp (i * η) < β * (u / β * Real.exp η) := mul_lt_mul_of_pos_left this hβ
      _ = u * Real.exp η := by field_simp

theorem ceil_log_upper_bound {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (boolean_component_weight : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * Real.exp (K * η)) : ⌈Real.log (v / β) / η⌉₊ ≤ K := by
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hη, Real.log_le_iff_le_exp (div_pos boolean_component_weight hβ), div_le_iff₀ hβ]
  linarith

theorem ceil_log_monotone_in_argument {β u v η : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) (hη : 0 < η) :
    ⌈Real.log (u / β) / η⌉₊ ≤ ⌈Real.log (v / β) / η⌉₊ :=
  Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hu hβ) (div_le_div_of_nonneg_right huv hβ.le)) hη.le)

theorem kernel_measurable (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (weighted_average_with_threshold e η h β j₁ j₂) := by
  unfold weighted_average_with_threshold
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (normalized_partial_sum e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

theorem continuous_step_function_integral_and_exponential_bounds (A α : ℕ) : Continuous (clamped_linear_ramp A α) := by
  unfold clamped_linear_ramp
  fun_prop

theorem bounded_by_one_step_function_integral_and_exponential_bounds (A α : ℕ) (x : ℝ) : clamped_linear_ramp A α x ≤ 1 := min_le_left _ _

theorem at_zero_smooth_weight_sieve (A k : ℕ) : clamped_linear_ramp A k 0 = 0 := by
  unfold clamped_linear_ramp
  rw [mul_zero, zero_sub, max_eq_right (by simp : -(k : ℝ) ≤ 0)]
  simp

theorem transform_of_base_orbit (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  rw [Set.indicator_apply]
  simp only [Set.mem_Icc]
  split_ifs <;> simp

end step_function_integral_and_exponential_bounds
end additive_combinatorics_sieve
