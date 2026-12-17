module

public import Proofs.measure_test_function_limit

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime]

private def quadratic_periodic_function (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma quadratic_periodic_function_continuous (hp : 1 < p) : Continuous (quadratic_periodic_function p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma quadratic_periodic_function_periodic : Function.Periodic (quadratic_periodic_function p) 1 := fun t => by simp [quadratic_periodic_function]
private lemma quadratic_periodic_function_bounded (hp : 1 < p) : ∃ C, ∀ t, ‖quadratic_periodic_function p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (quadratic_periodic_function_periodic.compact_of_continuous one_ne_zero (quadratic_periodic_function_continuous hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def integral_log_power_shift (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, quadratic_periodic_function p (Real.logb p μ - u) ∂m
private lemma integral_ceiling_identity {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * integral_log_power_shift p m (Real.logb p l) := by
  have corollary_Q : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [integral_log_power_shift, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add corollary_Q, Real.rpow_logb corollary_Q hb1 (div_pos hl hμ0)]
  simp only [quadratic_periodic_function]; field_simp
private lemma integral_shift_identity_probabilistic_independence_bounds_3 {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, integral_log_power_shift p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, quadratic_periodic_function p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold integral_log_power_shift
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => quadratic_periodic_function p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      quadratic_periodic_function_periodic.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := quadratic_periodic_function_bounded hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((quadratic_periodic_function_continuous hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma measure_function_equality {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (top_val_eq : m Set.univ = m' Set.univ) (hk : ∀ u, integral_log_power_shift p m u ≤ integral_log_power_shift p m' u) (u : ℝ) :
    integral_log_power_shift p m u = integral_log_power_shift p m' u := by
  obtain ⟨C, hC⟩ := quadratic_periodic_function_bounded hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (integral_log_power_shift p n) := fun n _ =>
    continuous_of_dominated (fun u => ((quadratic_periodic_function_continuous hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (quadratic_periodic_function_continuous hp).comp (continuous_const.sub continuous_id))
  set F := fun u => integral_log_power_shift p m' u - integral_log_power_shift p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      integral_shift_identity_probabilistic_independence_bounds_3 hp, integral_shift_identity_probabilistic_independence_bounds_3 hp]
    simp [integral_const, Measure.real, top_val_eq]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem measure_uniqueness_via_integral_bound {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have corollary_Q : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have submodule_map_eq : ∀ u, integral_log_power_shift p m u ≤ integral_log_power_shift p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos corollary_Q u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, integral_ceiling_identity hp h hpos, integral_ceiling_identity hp h' hpos,
      Real.logb_rpow corollary_Q (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine entropy_decomposition_determinant.probabilistic_independence_bounds.measure_equality_on_Ico_support h h' fun l hl => ?_
  simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function.integral_quadratic_expression, entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function.const, entropy_decomposition_determinant.probabilistic_independence_bounds.bounded_measurable_function.ceil_power_scale,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [integral_ceiling_identity hp h (NNReal.coe_pos.2 hl), integral_ceiling_identity hp h' (NNReal.coe_pos.2 hl),
    measure_function_equality hp hm submodule_map_eq]

end entropy_decomposition_determinant.probabilistic_independence_bounds
