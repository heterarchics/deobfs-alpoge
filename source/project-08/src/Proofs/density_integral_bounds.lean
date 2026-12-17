module

public import Proofs.orthogonality_sum_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {η l : ℝ}

theorem interval_indicator_equals_one_on_shifted_submodule {μ : ℝ} (hμ : μ ∈ shift_join η l) : interval_indicator_probabilistic_independence_bounds_2 η l μ = 1 := Set.indicator_of_mem hμ _
theorem density_vanishes_outside_support {μ : ℝ} (hμ : μ ∉ shift_join η l) : interval_indicator_probabilistic_independence_bounds_2 η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem lo_positive_row_ops_weighted_comb (h : sieve_parameter_conditions p η l) : 0 < lo η l := mul_pos (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem equals_lo_times_exp (h : sieve_parameter_conditions p η l) : hi_embedding η l = lo η l * Real.exp (eval_option_pl_u η) := by
  have : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [eval_option_pl_u, Real.exp_log (div_pos (by linarith [h.eta_pos]) this), hi_embedding, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : admissible_data_probabilistic_independence_bounds p M) (hm : B.m = inverse_density_measure p) (h : sieve_parameter_conditions p η l) {d : finsupp_zmod_p p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : measurable_bdd_above_condition p a) (ha' : measurable_bdd_above_condition p a')
private theorem ae_mem_Ico_one_p : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.complement_Ico_measure_zero
private theorem integrable_abs_pow_on_domain (n : ℕ) : Integrable (fun μ => μ ^ n * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1))) ?_
  filter_upwards [ae_mem_Ico_one_p B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ shift_join η l
  · simpa [interval_indicator_equals_one_on_shifted_submodule hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [density_vanishes_outside_support hw]
include hm h hd ha ha'
theorem dist_squared_formula (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * interval_indicator_probabilistic_independence_bounds_2 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * eval_option_pl_u η + 2 * A * b * (hi_embedding η l - lo η l) + b ^ 2 * ((hi_embedding η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.first_three_moments
  have n₀ : Integrable (fun μ => (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) B.m := by simpa using integrable_abs_pow_on_domain (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) B.m := by simpa using integrable_abs_pow_on_domain (η := η) (l := l) B 1
  rw [dist_B_F_squared_integral B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_abs_pow_on_domain B 2).const_mul _))
  filter_upwards [ae_mem_Ico_one_p B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ shift_join η l
  · rw [interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one]
    ring
  · simp [density_vanishes_outside_support hw]
omit ha' in
theorem norm_squared_formula_orthogonal_lift_decomposition_2 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * interval_indicator_probabilistic_independence_bounds_2 η l μ) :
    norm_from_origin (B.F a d) ^ 2 = A ^ 2 * eval_option_pl_u η + 2 * A * b * (hi_embedding η l - lo η l) + b ^ 2 * ((hi_embedding η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [norm_from_origin, ← B_F_zero B hd]
  exact dist_squared_formula B hm h hd ha zero_orthogonal_lift_decomposition A b fun μ hμ => by simpa using e μ hμ
theorem dist_bound_via_meet {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * interval_indicator_probabilistic_independence_bounds_2 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(eval_option_pl_u η) := by
  have n₀ : Integrable (fun μ => (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) B.m := by simpa using integrable_abs_pow_on_domain (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_B_F_squared_integral B ha ha' hd, ← h.first_three_moments.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [ae_mem_Ico_one_p B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ shift_join η l
  · simp [interval_indicator_equals_one_on_shifted_submodule hw]
  · simp [density_vanishes_outside_support hw]
end Dist

def scaled_gamma_minus_mu (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def gamma_support_indicator (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem scaled_gamma_satisfies_condition (hγ : measurable_bdd_above_condition p γ) (k : ℕ) : measurable_bdd_above_condition p (scaled_gamma_minus_mu k γ) := (hγ.smul k).sub_2 measurable_real_toNNReal
theorem gamma_indicator_satisfies_condition (hγ : measurable_bdd_above_condition p γ) : measurable_bdd_above_condition p (gamma_support_indicator γ) :=
  measurable_bdd_above_condition.to_nnreal_instance.admissible_indicator (hγ.1 (measurableSet_singleton 0).compl)
theorem both_zero_at_gamma_zero (h : γ μ = 0) : scaled_gamma_minus_mu k γ μ = 0 ∧ gamma_support_indicator γ μ = 0 := by simp [scaled_gamma_minus_mu, gamma_support_indicator, h]
theorem values_when_gamma_dominates (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (scaled_gamma_minus_mu k γ μ : ℝ) = k * γ μ - μ ∧ (gamma_support_indicator γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [scaled_gamma_minus_mu, NNReal.coe_sub le, gamma_support_indicator, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
